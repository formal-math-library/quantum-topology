/-
Complexes of formal direct sums up to the order of their summands.
-/
import Canon.Lemmas.BarNatan.ComplexOperation
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Complexes up to relabelling

A relabelling of formal direct sums lists the summands in another order and changes each of them by
a morphism of a given class.  The operations of functors on complexes respect relabellings, and they
satisfy the unit law and associativity up to relabelling.

## Main definitions

* `BarNatan.relabelling W`: the relabellings with entries in `W`.
* `BarNatan.IsRelabelled W K L`: the complexes `K` and `L` are isomorphic through relabellings.

## Main results

* `BarNatan.relabelling_operationMap`: the operation on chain maps keeps relabellings.
* `BarNatan.IsRelabelled.complexOperation`: the operation of a functor respects relabelling.
* `BarNatan.isRelabelled_complexOperation_eval`, `BarNatan.isRelabelled_complexOperation_sigmaComp`:
  the unit law and associativity.
-/

open CategoryTheory

namespace BarNatan

universe v v' v'' u u' u''

section Mat

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- The matrices that relabel the summands: for one bijection of the summands the entries between
corresponding ones lie in `W` and all others are zero. -/
def relabelling (W : MorphismProperty A) : MorphismProperty (Mat_ A) := fun M N f =>
  ∃ σ : M.ι ≃ N.ι, (∀ a, W (f a (σ a))) ∧ ∀ a b, σ a ≠ b → f a b = 0

variable {W : MorphismProperty A}

instance [W.ContainsIdentities] : (relabelling W).ContainsIdentities where
  id_mem M := ⟨Equiv.refl _, fun a => by
    rw [Equiv.refl_apply]
    erw [Mat_.id_apply_self]
    exact W.id_mem _, fun a b h => Mat_.id_apply_of_ne M a b h⟩

instance [W.IsStableUnderComposition] : (relabelling W).IsStableUnderComposition where
  comp_mem {M N P} f g := by
    rintro ⟨σ, hf, hf0⟩ ⟨τ, hg, hg0⟩
    refine ⟨σ.trans τ, fun a => ?_, fun a c h => ?_⟩
    · have e : (f ≫ g) a (τ (σ a)) = f a (σ a) ≫ g (σ a) (τ (σ a)) :=
        (Mat_.comp_apply f g a _).trans (Finset.sum_eq_single (σ a)
          (fun b _ hb => by rw [hf0 a b hb.symm, Limits.zero_comp])
          fun h => absurd (Finset.mem_univ _) h)
      exact e ▸ W.comp_mem _ _ (hf a) (hg (σ a))
    · refine (Mat_.comp_apply f g a c).trans (Finset.sum_eq_zero fun b _ => ?_)
      by_cases hb : σ a = b
      · subst hb
        rw [hg0 (σ a) c h, Limits.comp_zero]
      · rw [hf0 a b hb, Limits.zero_comp]

/-- The inverse of a relabelling is one. -/
theorem relabelling_inv (hW : ∀ {X Y : A} (e : X ≅ Y), W e.hom → W e.inv) {M N : Mat_ A}
    (e : M ≅ N) (h : relabelling W e.hom) : relabelling W e.inv := by
  classical
  obtain ⟨σ, hσ, h0⟩ := h
  have h1 : ∀ a, e.hom a (σ a) ≫ e.inv (σ a) a = 𝟙 (M.X a) := fun a => by
    have h := congrFun (congrFun e.hom_inv_id a) a
    refine Eq.trans ?_ (h.trans (Mat_.id_apply_self M a))
    refine ((Mat_.comp_apply e.hom e.inv a a).trans (Finset.sum_eq_single (σ a)
      (fun b _ hb => by rw [h0 a b hb.symm, Limits.zero_comp])
      fun h => absurd (Finset.mem_univ _) h)).symm
  have h2 : ∀ b a, e.inv b a ≫ e.hom a (σ a) = (𝟙 N : Mat_.Hom _ _) b (σ a) := fun b a => by
    refine Eq.trans ?_ (congrFun (congrFun e.inv_hom_id b) (σ a))
    exact ((Mat_.comp_apply e.inv e.hom b (σ a)).trans (Finset.sum_eq_single a
      (fun c _ hc => by rw [h0 c (σ a) fun h => hc (σ.injective h), Limits.comp_zero])
      fun h => absurd (Finset.mem_univ _) h)).symm
  refine ⟨σ.symm, fun b => ?_, fun b a h => ?_⟩
  · obtain ⟨a, rfl⟩ := σ.surjective b
    rw [Equiv.symm_apply_apply]
    exact hW ⟨e.hom a (σ a), e.inv (σ a) a, h1 a,
      (h2 (σ a) a).trans (Mat_.id_apply_self N _)⟩ (hσ a)
  · have h' := h2 b a
    rw [Mat_.id_apply_of_ne N b (σ a) fun h' => h (by rw [h', Equiv.symm_apply_apply])] at h'
    have : IsIso (e.hom a (σ a)) :=
      ⟨e.inv (σ a) a, h1 a, (h2 (σ a) a).trans (Mat_.id_apply_self N _)⟩
    rwa [← cancel_mono (e.hom a (σ a)), Limits.zero_comp]

/-- The isomorphism of a bijection of the summands is a relabelling. -/
theorem relabelling_matIsoOfEquiv {M N : Mat_ A} (φ : M.ι ≃ N.ι) (u : ∀ a, M.X a ≅ N.X (φ a))
    (hu : ∀ a, W (u a).hom) : relabelling W (matIsoOfEquiv φ u).hom :=
  ⟨φ, fun a => (matIsoOfEquiv_hom_apply φ u a).symm ▸ hu a,
    fun a b h => matIsoOfEquiv_hom_apply_of_ne φ u a b h⟩

/-- Formal direct sums without summands are relabellings of one another. -/
theorem relabelling_of_isEmpty {M N : Mat_ A} [IsEmpty M.ι] [IsEmpty N.ι] (f : M ⟶ N) :
    relabelling W f :=
  ⟨Equiv.equivOfIsEmpty _ _, isEmptyElim, fun a => isEmptyElim a⟩

/-- In a category without zero objects only the empty sum is a zero object. -/
theorem isEmpty_ι_of_isZero (hA : ∀ X : A, ¬Limits.IsZero X) {M : Mat_ A} (h : Limits.IsZero M) :
    IsEmpty M.ι :=
  ⟨fun a => hA (M.X a) ((Limits.IsZero.iff_id_eq_zero _).2 ((Mat_.id_apply_self M a).symm.trans
    (congrFun (congrFun (h.eq_of_src (𝟙 M) 0) a) a)))⟩

/-- The components of `complexIsoOfEquivOn` are relabellings. -/
theorem relabelling_dite {M N : Mat_ A} {p : Prop} [Decidable p] {φ : p → (M.ι ≃ N.ι)}
    {u : ∀ (hp : p) a, M.X a ≅ N.X (φ hp a)} {e : ¬p → (M ≅ N)} (hu : ∀ hp a, W (u hp a).hom)
    (hM : ¬p → IsEmpty M.ι) (hN : ¬p → IsEmpty N.ι) :
    relabelling W (if hp : p then matIsoOfEquiv (φ hp) (u hp) else e hp).hom := by
  by_cases hp : p
  · rw [dif_pos hp]
    exact relabelling_matIsoOfEquiv _ _ (hu hp)
  · have := hM hp
    have := hN hp
    exact relabelling_of_isEmpty _

end Mat

section Operation

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']
variable {F F' : (∀ i, C i) ⥤ C'} {W : ∀ i, MorphismProperty (C i)} {W' : MorphismProperty C'}

/-- **The operation on chain maps keeps relabellings**, when the functor takes families of
morphisms of the given classes to the given class. -/
theorem relabelling_operationMap (hF : IsSlotAdditive F)
    (hW : ∀ (X Y : ∀ i, C i) (f : X ⟶ Y), (∀ i, W i (f i)) → W' (F.map f))
    {Ω Ω' : ∀ i, CochainComplex (Mat_ (C i)) ℤ} (f : ∀ i, Ω i ⟶ Ω' i)
    (hf : ∀ i p, relabelling (W i) ((f i).f p)) {S S' : ι → Finset ℤ}
    (hS : ∀ i q, q ∉ S i → Limits.IsZero ((Ω i).X q))
    (hS' : ∀ i q, q ∉ S' i → Limits.IsZero ((Ω' i).X q))
    (hSe : ∀ i q, q ∉ S i → IsEmpty ((Ω i).X q).ι)
    (hSe' : ∀ i q, q ∉ S' i → IsEmpty ((Ω' i).X q).ι) (r : ℤ) :
    relabelling W' ((operationMap hF f S S' hS hS').f r) := by
  choose σ hσ h0 using hf
  -- the bijection of all summands of one complex
  let flat : ∀ i, (flatObj (Ω i) (S i)).ι ≃ (flatObj (Ω' i) (S' i)).ι := fun i =>
    { toFun := fun x => ⟨⟨x.1, by
        by_contra h
        exact (hSe' i x.1 h).false (σ i x.1 x.2)⟩, σ i x.1 x.2⟩
      invFun := fun y => ⟨⟨y.1, by
        by_contra h
        exact (hSe i y.1 h).false ((σ i y.1).symm y.2)⟩, (σ i y.1).symm y.2⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  have hflat : ∀ i x, W i (flatMap (f i) (S i) (S' i) x (flat i x)) := fun i x => by
    show W i (homFamily (f i) (x.1 : ℤ) (x.1 : ℤ) x.2 (σ i x.1 x.2))
    rw [homFamily_self]
    exact hσ i x.1 x.2
  have hflat0 : ∀ i x y, flat i x ≠ y → flatMap (f i) (S i) (S' i) x y = 0 := by
    rintro i ⟨p, a⟩ ⟨q, b⟩ h
    show homFamily (f i) (p : ℤ) (q : ℤ) a b = 0
    by_cases hpq : (p : ℤ) = q
    · obtain ⟨p, hp⟩ := p
      obtain ⟨q, hq⟩ := q
      obtain rfl : p = q := hpq
      rw [homFamily_self]
      exact h0 i p a b fun hab => h (Sigma.ext rfl (heq_of_eq hab))
    · rw [homFamily_of_ne _ hpq]
      rfl
  refine ⟨(Equiv.piCongrRight flat).subtypeEquiv fun x => Iff.rfl,
    fun x => hW _ _ _ fun i => hflat i (x.1 i), fun x y h => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 fun h' => h (Subtype.ext h')
  exact hF.map_eq_zero _ i (hflat0 i _ _ hi)

end Operation

section Kom

variable {A : Type u} [Category.{v} A] [Preadditive A] {W : MorphismProperty A}

/-- Formal complexes that are the same up to the order of their summands and morphisms of `W`
between these. -/
def IsRelabelled (W : MorphismProperty A) (K L : Kom (Mat_ A)) : Prop :=
  ∃ e : K ≅ L, ∀ r, relabelling W (e.hom.hom.f r)

namespace IsRelabelled

variable {K L M : Kom (Mat_ A)}

protected theorem refl [W.ContainsIdentities] (K : Kom (Mat_ A)) : IsRelabelled W K K :=
  ⟨Iso.refl K, fun r => (relabelling W).id_mem (K.obj.X r)⟩

protected theorem trans [W.IsStableUnderComposition] (h : IsRelabelled W K L)
    (h' : IsRelabelled W L M) : IsRelabelled W K M :=
  ⟨h.choose ≪≫ h'.choose, fun r =>
    (relabelling W).comp_mem _ _ (h.choose_spec r) (h'.choose_spec r)⟩

protected theorem symm (hW : ∀ {X Y : A} (e : X ≅ Y), W e.hom → W e.inv)
    (h : IsRelabelled W K L) : IsRelabelled W L K :=
  ⟨h.choose.symm, fun r => relabelling_inv hW
    ((HomologicalComplex.eval _ _ r).mapIso ((ObjectProperty.ι _).mapIso h.choose))
    (h.choose_spec r)⟩

end IsRelabelled

end Kom

section KomOperation

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']
variable {F F' : (∀ i, C i) ⥤ C'} {W : ∀ i, MorphismProperty (C i)} {W' : MorphismProperty C'}

/-- **The operation of a functor respects relabelling.** -/
theorem IsRelabelled.complexOperation (hF : IsSlotAdditive F)
    (hW : ∀ (X Y : ∀ i, C i) (f : X ⟶ Y), (∀ i, W i (f i)) → W' (F.map f))
    (hC : ∀ i (X : C i), ¬Limits.IsZero X) {Ω Ω' : ∀ i, Kom (Mat_ (C i))}
    (h : ∀ i, IsRelabelled (W i) (Ω i) (Ω' i)) :
    IsRelabelled W' (BarNatan.complexOperation F Ω) (BarNatan.complexOperation F Ω') :=
  ⟨complexOperationIso hF fun i => (h i).choose, relabelling_operationMap hF hW _
    (fun i => (h i).choose_spec) (fun i => isZero_of_notMem_nonzeroDegrees (Ω i))
    (fun i => isZero_of_notMem_nonzeroDegrees (Ω' i))
    (fun i q hq => isEmpty_ι_of_isZero (hC i) (isZero_of_notMem_nonzeroDegrees (Ω i) q hq))
    fun i q hq => isEmpty_ι_of_isZero (hC i) (isZero_of_notMem_nonzeroDegrees (Ω' i) q hq)⟩

/-- Naturally isomorphic functors have the same operations up to relabelling. -/
theorem isRelabelled_complexOperation_of_iso (hF : IsSlotAdditive F) (hF' : IsSlotAdditive F')
    (α : F ≅ F') (hα : ∀ X, W' (α.hom.app X)) (Ω : ∀ i, Kom (Mat_ (C i))) :
    IsRelabelled W' (complexOperation F Ω) (complexOperation F' Ω) :=
  ⟨complexOperationCongr hF hF' α Ω, fun _ => relabelling_dite (fun _ _ => hα _)
    (fun h => absurd trivial h) fun h => absurd trivial h⟩

end KomOperation

section Unit

variable {ι : Type} [Fintype ι] [LinearOrder ι] [Unique ι]
variable {A : Type u} [Category.{v} A] [Preadditive A] {W : MorphismProperty A}

/-- **The operation of the projection of a product with one factor is the identity** up to the
order of the summands. -/
theorem isRelabelled_complexOperation_eval [W.ContainsIdentities]
    (hA : ∀ X : A, ¬Limits.IsZero X) (K : Kom (Mat_ A)) :
    IsRelabelled W K (complexOperation (Pi.eval (fun _ : ι => A) default) fun _ => K) :=
  ⟨(complexOperationUnitIso K).symm, fun q => relabelling_dite (fun _ _ => W.id_mem _)
    (fun hq => isEmpty_ι_of_isZero hA (isZero_of_notMem_nonzeroDegrees K q hq))
    fun hq => ⟨fun x => hq (by
      have h := x.2
      rw [Fintype.sum_unique] at h
      exact h ▸ (x.1 default).1.2)⟩⟩

end Unit

section Sigma

variable {κ : Type} [Fintype κ] [LinearOrder κ]
variable {J : κ → Type} [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i)]
variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ a, Category.{v} (C a)] [∀ a, Preadditive (C a)]
variable {D : κ → Type u'} [∀ i, Category.{v'} (D i)] [∀ i, Preadditive (D i)]
variable {E : Type u''} [Category.{v''} E] [Preadditive E]
variable {W : ∀ i, MorphismProperty (D i)} [∀ i, (W i).ContainsIdentities] {W' : MorphismProperty E}
  [W'.IsMultiplicative]

/-- **The operations compose** up to relabelling. -/
theorem isRelabelled_complexOperation_sigmaComp (e : (Σ i, J i) ≃ ι)
    (he₁ : ∀ (i i' : κ) (j : J i) (j' : J i'), i < i' → e ⟨i, j⟩ < e ⟨i', j'⟩)
    (he₂ : ∀ (i : κ) (j j' : J i), j < j' → e ⟨i, j⟩ < e ⟨i, j'⟩)
    {F : ∀ i, (∀ j, C (e ⟨i, j⟩)) ⥤ D i} {G : (∀ i, D i) ⥤ E} (hF : ∀ i, IsSlotAdditive (F i))
    (hG : IsSlotAdditive G)
    (hW : ∀ (X Y : ∀ i, D i) (f : X ⟶ Y), (∀ i, W i (f i)) → W' (G.map f))
    (hD : ∀ i (X : D i), ¬Limits.IsZero X) (Ω : ∀ a, Kom (Mat_ (C a))) :
    IsRelabelled W' (complexOperation (sigmaComp e F G) Ω)
      (complexOperation G fun i => complexOperation (F i) fun j => Ω (e ⟨i, j⟩)) := by
  refine ⟨complexOperationSigmaIso e he₁ he₂ hF hG Ω, fun r => (relabelling W').comp_mem _ _
    (relabelling_dite (fun _ _ => W'.id_mem _) (fun h => absurd trivial h)
      fun h => absurd trivial h) ?_⟩
  have h1 := fun i q hq => isZero_operationComplex_X_of_notMem (F i)
    (fun j => (Ω (e ⟨i, j⟩)).obj) (fun j => nonzeroDegrees (Ω (e ⟨i, j⟩))) q hq
  have h2 := fun i => isZero_of_notMem_nonzeroDegrees (complexOperation (F i) fun j => Ω (e ⟨i, j⟩))
  exact relabelling_operationMap hG hW (fun i => 𝟙 _) (fun i p => (relabelling (W i)).id_mem _)
    h1 h2 (fun i q hq => isEmpty_ι_of_isZero (hD i) (h1 i q hq))
    (fun i q hq => isEmpty_ι_of_isZero (hD i) (h2 i q hq)) r

end Sigma

section Reslot

variable {ι ι' : Type} [Fintype ι] [LinearOrder ι] [Fintype ι'] [LinearOrder ι']
variable {C : ι → Type u} [∀ a, Category.{v} (C a)] [∀ a, Preadditive (C a)]
variable {E : Type u'} [Category.{v'} E] [Preadditive E]
variable {W : ∀ i, MorphismProperty (C i)} [∀ i, (W i).ContainsIdentities] {W' : MorphismProperty E}
  [W'.IsMultiplicative]

/-- **Relisting the slots in the same order** does not change the operation up to relabelling. -/
theorem isRelabelled_complexOperation_slotComp (f : ι' ≃ ι) (hf : ∀ c c', c < c' → f c < f c')
    {H : (∀ c, C (f c)) ⥤ E} (hH : IsSlotAdditive H)
    (hW : ∀ (X Y : ∀ c, C (f c)) (g : X ⟶ Y), (∀ c, W (f c) (g c)) → W' (H.map g))
    (hWi : ∀ i {X Y : C i} (e : X ≅ Y), W i e.hom → W i e.inv)
    (hC : ∀ i (X : C i), ¬Limits.IsZero X) (Ω : ∀ a, Kom (Mat_ (C a))) :
    IsRelabelled W' (complexOperation (slotComp f H) Ω) (complexOperation H fun c => Ω (f c)) :=
  (isRelabelled_complexOperation_sigmaComp ((Equiv.sigmaPUnit ι').trans f)
    (fun c c' _ _ h => hf c c' h)
    (fun _ j j' h => absurd (Subsingleton.elim j j' ▸ h) (lt_irrefl j'))
    (fun _ => isSlotAdditive_eval) hH hW (fun c => hC (f c)) Ω).trans
    (IsRelabelled.complexOperation hH hW (fun c => hC (f c)) fun c =>
      (isRelabelled_complexOperation_eval (hC (f c)) (Ω (f c))).symm (hWi (f c)))

end Reslot

end BarNatan
