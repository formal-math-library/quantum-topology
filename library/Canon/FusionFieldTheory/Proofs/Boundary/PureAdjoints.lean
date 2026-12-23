/-
Right adjoints recognised by non-zero maps in semisimple categories of 1-morphisms.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.PartTransfer
import Canon.FusionFieldTheory.Proofs.Boundary.UnitAdjoint
import Canon.FusionFieldTheory.Proofs.Powers.FamilyRealisers
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowTranspose
import Canon.Lemmas.FusionFieldTheory.Extension.CyclicHom

/-!
# Pure adjoints

Call an arrow pure when any two arrows to which it maps nontrivially have a nontrivial map between
them. In a part, if `d` and `e` are pure and `d ≫ e` is an identity, then `d` and `e` are simple,
so `e` is every right adjoint of `d`: only nontrivial maps and classes of composites occur.

## Main results

* `FusionFieldTheory.Boundary.eq_zero_or_isIso_member`: members of a simple basis are simple.
* `FusionFieldTheory.Boundary.exists_iso_member_of_pure`: pure objects over a commutative unit.
* `FusionFieldTheory.Boundary.homMk_eq_of_pure_part`: **pure right adjoints in a part.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat Limits
open FusionFieldTheory.Dualizable
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

universe w u₁ v₁ u₂ v₂

/-- Any two arrows to which `d` maps nontrivially have a nontrivial map between them. -/
abbrev IsPure {H : Type u₁} [Category.{v₁} H] (d : H) : Prop :=
  ∀ {X Y : H}, Nontrivial (d ⟶ X) → Nontrivial (d ⟶ Y) → Nontrivial (X ⟶ Y)

section Basis

variable {k : Type w} [Field k] {H : Type u₁} [Category.{v₁} H] [Preadditive H] [Linear k H]
  (S : SimpleBasis k H)

/-- **Members of a simple basis are simple**, when monomorphisms split. -/
theorem eq_zero_or_isIso_member [HasKernels H] [SplitMonoCategory H] (s : S.Index)
    (f : S.obj s ⟶ S.obj s) : f = 0 ∨ IsIso f := by
  have := S.hom_finite (S.obj s) (S.obj s)
  by_cases h : kernel.ι f = 0
  · right
    have : Mono f := Preadditive.mono_of_cancel_zero f fun g hg => by
      rw [← kernel.lift_ι f g hg, h, comp_zero]
    obtain ⟨g, hg : g ≫ f = 𝟙 _⟩ := (LinearMap.injective_iff_surjective
      (f := Linear.rightComp k (S.obj s) f)).1 (fun _ _ e => (cancel_mono f).1 e) (𝟙 _)
    have : IsSplitEpi f := IsSplitEpi.mk' ⟨g, hg⟩
    exact isIso_of_mono_of_isSplitEpi f
  · left
    obtain ⟨t, i, hi⟩ := S.exists_component_ne_zero _ h
    obtain rfl : t = s := by
      by_contra ht
      exact hi (S.eq_zero ht _)
    have hm : S.mult t (kernel f) = S.mult t (S.obj t) := by
      refine le_antisymm (S.mult_le_of_mono t (kernel.ι f)) ?_
      rw [S.mult_self]
      exact S.mult_pos_of_ne_zero i fun h0 => hi (by rw [h0, zero_comp])
    have := S.hom_finite (S.obj t) (kernel f)
    obtain ⟨g, hg : g ≫ kernel.ι f = 𝟙 _⟩ :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := Linear.rightComp k (S.obj t) (kernel.ι f))
      ((S.mult_mul t _).symm.trans ((congrArg (· * _) hm).trans (S.mult_mul t _)))).1
          (fun _ _ e => (cancel_mono _).1 e) (𝟙 _)
    rw [← Category.id_comp f, ← hg, Category.assoc, kernel.condition, comp_zero]

/-- **Pure objects over a commutative unit are members.** An object which an additive functor
takes to a non-zero object with commutative endomorphisms is a member, if any two objects to
which it maps nontrivially have a nontrivial map between them. -/
theorem exists_iso_member_of_pure {d : H} (hd : IsPure d) {H' : Type u₂} [Category.{v₂} H']
    [Preadditive H'] (F : H ⥤ H') [F.Additive] {o : H'} (i : F.obj d ≅ o)
    (hcomm : ∀ u v : o ⟶ o, u ≫ v = v ≫ u) (ho : 𝟙 o ≠ 0) :
    ∃ s, Nonempty (d ≅ S.obj s) := by
  obtain ⟨n, σ, ι, π, hip, hne, hsum⟩ := S.exists_decomposition d
  have hF : F.map (𝟙 d) ≠ 0 := fun h => ho (by
    rw [← i.inv_hom_id, ← Category.id_comp i.hom, ← F.map_id, h, zero_comp, comp_zero])
  have hπ : ∀ q, π q ≠ 0 := fun q h => S.id_ne_zero (σ q) (by rw [← hip, h, comp_zero])
  have hσ : ∀ q r, σ q = σ r := fun q r => by
    by_contra h
    obtain ⟨ρ, hρ⟩ := @exists_ne _ (hd ⟨⟨π q, 0, hπ q⟩⟩ ⟨⟨π r, 0, hπ r⟩⟩) (0 : S.obj (σ q) ⟶ _)
    exact hρ (S.eq_zero h ρ)
  have hc : ∀ u v : d ⟶ d, F.map u ≫ F.map v = F.map v ≫ F.map u := fun u v => by
    have h := hcomm (i.inv ≫ F.map u ≫ i.hom) (i.inv ≫ F.map v ≫ i.hom)
    simpa using h
  have hzero : ∀ q r, q ≠ r → F.map (π q ≫ ι q) = 0 := fun q r hqr => by
    let u := π q ≫ eqToHom (congrArg S.obj (hσ q r)) ≫ ι r
    let v := π r ≫ eqToHom (congrArg S.obj (hσ r q)) ≫ ι q
    have e₁ : u ≫ v = π q ≫ ι q := by simp [u, v, reassoc_of% (hip r)]
    have e₂ : v ≫ u = π r ≫ ι r := by simp [u, v, reassoc_of% (hip q)]
    have e : F.map (π q ≫ ι q) = F.map (π r ≫ ι r) :=
      (congrArg F.map e₁.symm).trans ((F.map_comp u v).trans ((hc u v).trans
        ((F.map_comp v u).symm.trans (congrArg F.map e₂))))
    calc F.map (π q ≫ ι q) = F.map (π q ≫ ι q) ≫ F.map (π q ≫ ι q) := by
          rw [← F.map_comp, Category.assoc, reassoc_of% (hip q)]
      _ = F.map (π q ≫ ι q) ≫ F.map (π r ≫ ι r) := by rw [← e]
      _ = 0 := by
          rw [← F.map_comp, Category.assoc, reassoc_of% (hne q r hqr), zero_comp, comp_zero,
            F.map_zero]
  obtain ⟨q, hq⟩ : ∃ q : Fin n, ∀ r, r = q := by
    by_contra hcon
    push Not at hcon
    refine hF ?_
    rw [← hsum, F.map_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    obtain ⟨r, hr⟩ := hcon q
    exact hzero q r hr.symm
  refine ⟨σ q, ⟨⟨π q, ι q, ?_, hip q⟩⟩⟩
  rw [← hsum, Finset.sum_eq_single q (fun r _ hr => absurd (hq r) hr)
    (fun h => absurd (Finset.mem_univ q) h)]

end Basis

section Transfer

variable {k : Type} [Field k] {C E : FinTensorCat.{0, 0, 1} k}

/-- Endomorphisms of a 1-morphism isomorphic to a member of a simple basis are zero or
invertible. -/
theorem eq_zero_or_isIso_of_iso_member {H : Type u₁} [Category.{v₁} H] [Preadditive H]
    [Linear k H] [HasKernels H] [SplitMonoCategory H] (S : SimpleBasis k H) {m : H} {s : S.Index}
    (i : m ≅ S.obj s) (a : m ⟶ m) : a = 0 ∨ IsIso a :=
  eq_zero_or_isIso_of_equiv (i.homCongr i)
    (fun a => ⟨fun _ => inferInstanceAs (IsIso (i.inv ≫ a ≫ i.hom)), fun H => by
      have := (i.homCongr i).symm_apply_apply a
      rw [← this, Iso.homCongr_symm, Iso.homCongr_apply]
      infer_instance⟩)
    (eq_zero_or_isIso_member S s) a

/-- Endomorphisms of the identity commute. -/
theorem comp_comm_id {B : Type u₁} [Bicategory B] {a : B} (f g : 𝟙 a ⟶ 𝟙 a) :
    f ≫ g = g ≫ f := by
  have hw := Bicategory.whisker_exchange f g
  simpa [Bicategory.unitors_equal, Bicategory.unitors_inv_equal] using hw.symm

/-- **Pure 1-morphisms composing to an identity are simple.** -/
theorem eq_zero_or_isIso_of_pure (hC : IsSeparable k C.carrier) (hE : IsSeparable k E.carrier)
    {M N : FinBimodCat k C E} [IsSemisimple M.carrier] [IsSemisimple N.carrier] {f : M ⟶ N}
    {e : N ⟶ M} (hf : IsPure f) (he : IsPure e) (α : f ≫ e ≅ 𝟙 M) (ho : 𝟙 (𝟙 M) ≠ 0) :
    (∀ a : f ⟶ f, a = 0 ∨ IsIso a) ∧ ∀ a : e ⟶ e, a = 0 ∨ IsIso a := by
  have := hasKernels_hom (M := M) (N := N) hC hE
  have := splitMonoCategory_hom (M := M) (N := N) hC hE
  have := hasKernels_hom (M := N) (N := M) hC hE
  have := splitMonoCategory_hom (M := N) (N := M) hC hE
  obtain ⟨S⟩ := exists_simpleBasis_functorCategory hC hE (M := M) (N := N)
  obtain ⟨S'⟩ := exists_simpleBasis_functorCategory hC hE (M := N) (N := M)
  obtain ⟨s, ⟨is⟩⟩ := exists_iso_member_of_pure S hf (Bicategory.postcomp M e) α comp_comm_id ho
  obtain ⟨r, ⟨ir⟩⟩ := exists_iso_member_of_pure S' he (Bicategory.precomp M f) α comp_comm_id ho
  exact ⟨eq_zero_or_isIso_of_iso_member S is, eq_zero_or_isIso_of_iso_member S' ir⟩

variable {q : Fin 2 → FinBimodCat k C E} {B : Type u₂} [Bicategory B] {p : Fin 2 → B}
  (Φ : HomTransfer q p)

/-- Purity along a transfer. -/
theorem isPure_inverse_obj {i j : Fin 2} {m : p i ⟶ p j} (hm : IsPure m) :
    IsPure ((Φ.equiv i j).inverse.obj m) := fun {_ _} hX hY =>
  have K := Functor.FullyFaithful.ofFullyFaithful (Φ.equiv i j).functor
  (K.homEquiv).nontrivial_congr.2 (hm
    (((K.homEquiv).trans
      (((Φ.equiv i j).counitIso.app m).homCongr (Iso.refl _))).nontrivial_congr.1 hX)
    (((K.homEquiv).trans
      (((Φ.equiv i j).counitIso.app m).homCongr (Iso.refl _))).nontrivial_congr.1 hY))

/-- An identity which is zero has only zero composites. -/
theorem id_eq_zero_of_id_id {M N : FinBimodCat k C E} [IsSemisimple M.carrier]
    (h : 𝟙 (𝟙 M) = 0) (m : N ⟶ M) : 𝟙 m = 0 := by
  have hw : m ◁ (0 : 𝟙 M ⟶ 𝟙 M) = 0 := (Bicategory.precomp M m).map_zero _ _
  rw [← (ρ_ m).inv_hom_id, ← Category.id_comp (ρ_ m).hom, ← Bicategory.whiskerLeft_id, h, hw]
  simp

include Φ in
/-- **Right adjoints along a transfer.** If `d ⊣ g` and `d ≫ e` is an identity with `d` and `e`
pure, then `g` is `e`. -/
theorem nonempty_iso_of_pure_transfer (hC : IsSeparable k C.carrier)
    (hE : IsSeparable k E.carrier) [IsSemisimple (q 0).carrier] [IsSemisimple (q 1).carrier]
    {d : p 0 ⟶ p 1} {g e : p 1 ⟶ p 0} (adj : Bicategory.Adjunction d g) (hd : IsPure d)
    (he : IsPure e) (α₀ : d ≫ e ≅ 𝟙 (p 0)) : Nonempty (g ≅ e) := by
  let T := (Φ.equiv 1 0)
  let f₀ := (Φ.equiv 0 1).inverse.obj d
  suffices h : Nonempty (T.inverse.obj g ≅ T.inverse.obj e) by
    obtain ⟨i⟩ := h
    exact ⟨(T.counitIso.app g).symm ≪≫ T.functor.mapIso i ≪≫ T.counitIso.app e⟩
  let α : f₀ ≫ T.inverse.obj e ≅ 𝟙 (q 0) := (Φ.equiv 0 0).functor.preimageIso
    ((Φ.compIso (i := 0) (j := 1) (l := 0) f₀ (T.inverse.obj e)).symm ≪≫
      Bicategory.whiskerRightIso ((Φ.equiv 0 1).counitIso.app d) _ ≪≫
      Bicategory.whiskerLeftIso d (T.counitIso.app e) ≪≫ α₀ ≪≫ Φ.idIso 0)
  by_cases ho : 𝟙 (𝟙 (q 0)) = 0
  · exact ⟨⟨0, 0, by rw [zero_comp, id_eq_zero_of_id_id ho],
      by rw [zero_comp, id_eq_zero_of_id_id ho]⟩⟩
  obtain ⟨hf, he'⟩ := eq_zero_or_isIso_of_pure hC hE (isPure_inverse_obj Φ hd)
    (isPure_inverse_obj Φ he) α ho
  let K := Functor.FullyFaithful.ofFullyFaithful T.inverse
  let L := Functor.FullyFaithful.ofFullyFaithful (Φ.equiv 0 1).inverse
  let J := Bicategory.conjugateEquiv adj adj
  have hJ : ∀ a, IsIso (J a) ↔ IsIso a := fun a => ⟨fun H => by
    rw [← J.symm_apply_apply a]; infer_instance, fun _ => inferInstance⟩
  have hg : ∀ a : T.inverse.obj g ⟶ T.inverse.obj g, a = 0 ∨ IsIso a :=
    eq_zero_or_isIso_of_equiv (K.homEquiv.symm.trans (J.symm.trans L.homEquiv))
      (fun a => by
        obtain ⟨b, rfl⟩ := K.homEquiv.surjective a
        obtain ⟨c, rfl⟩ := J.surjective b
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
        exact (isIso_iff_of_reflects_iso _ _).trans ((hJ c).trans
          (isIso_iff_of_reflects_iso _ _).symm))
      hf
  have hne : Nontrivial (T.inverse.obj g ⟶ T.inverse.obj e) := by
    refine K.homEquiv.nontrivial_congr.1 ((((Iso.refl _).homCongr α₀).symm.trans
      (Extension.idHomCompEquiv adj e)).nontrivial_congr.1 ?_)
    refine (((Φ.idIso 0).homCongr (Φ.idIso 0)).trans
      (Functor.FullyFaithful.ofFullyFaithful
        (Φ.equiv 0 0).functor).homEquiv.symm).nontrivial_congr.2 ⟨⟨𝟙 _, 0, ho⟩⟩
  obtain ⟨φ, hφ⟩ := exists_ne (0 : T.inverse.obj g ⟶ T.inverse.obj e)
  have := hasKernels_hom (M := q 1) (N := q 0) hC hE
  have := splitMonoCategory_hom (M := q 1) (N := q 0) hC hE
  have := isIso_of_eq_zero_or_isIso hg he' hφ
  exact ⟨asIso φ⟩

end Transfer

section Part

variable {k : Type} [Field k] [CharZero k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hD : IsSymmetricMonoidalComplete D) {F : Set (EdgeClasses A)}
  (hF : F ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)
  {x y : (D.obj (1 : ℕ)).Obj}

/-- Classes of arrows are pure when their 1-morphisms are. -/
theorem isPure_arr {X : NUpleSimplicialSpace.{0} 2} (hX : IsCompleteNFoldSegal X) {a b : X.Obj}
    {p : (X.homSpace a b).Obj} (hp : IsPure (hoCat.mk p)) : IsPure (arr (n := 0) hX p) :=
  fun {Z W} hZ hW => by
    obtain ⟨s, rfl⟩ := exists_arrFunctor_obj_eq (n := 0) hX a b Z
    obtain ⟨t, rfl⟩ := exists_arrFunctor_obj_eq (n := 0) hX a b W
    exact (nontrivial_hom_arr_iff hX s t).1
      (hp ((nontrivial_hom_arr_iff hX p s).2 hZ) ((nontrivial_hom_arr_iff hX p t).2 hW))

include P hD hF hι in
/-- **Pure right adjoints in a part.** If `d ⊣ g`, the composite of `d` and `e` is an identity and
both are pure among the classes of arrows, then `g` has the class of `e`. -/
theorem homMk_eq_of_pure_part {X : NUpleSimplicialSpace.{0} 2}
    (hXD : (D.obj (1 : ℕ)).homSpace x y = X) (hX : IsCompleteNFoldSegal X) {u v : X.Obj}
    {d : (X.homSpace u v).Obj} {g e : (X.homSpace v u).Obj}
    (adj : Bicategory.Adjunction (arr (n := 0) hX d) (arr (n := 0) hX g))
    (hd : IsPure (hoCat.mk d)) (he : IsPure (hoCat.mk e))
    (h : hoCat.homMk d ≫ hoCat.homMk e = 𝟙 _) : hoCat.homMk g = hoCat.homMk e := by
  obtain ⟨C, E, q, hC, hE, hq, ⟨Φ⟩⟩ : ∃ (C E : FinTensorCat.{0, 0, 1} k)
      (q : Fin 2 → FinBimodCat k C E), IsSeparable k C.carrier ∧ IsSeparable k E.carrier ∧
      (∀ i, IsSemisimple (q i).carrier) ∧
      Nonempty (HomTransfer q fun i => pt (n := 0) hX (![u, v] i)) := by
    subst hXD
    with_reducible exact exists_transfer_part P hD hF hι hX ![u, v]
  have := hq 0
  have := hq 1
  obtain ⟨c, hc, ⟨ic⟩⟩ := exists_comp_arr_iso hX d e
  obtain ⟨jc⟩ := nonempty_arr_iso hX (hc.trans (h.trans (hoCat.homMk_idHom u).symm))
  exact Extension.homMk_eq_of_arr_iso hX (nonempty_iso_of_pure_transfer Φ hC hE adj
    (isPure_arr hX hd) (isPure_arr hX he) (ic ≪≫ jc ≪≫ arrIdIso hX u))

end Part

end FusionFieldTheory.Boundary
