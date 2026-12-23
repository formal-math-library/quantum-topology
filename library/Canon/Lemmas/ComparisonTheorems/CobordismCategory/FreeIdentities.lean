import Canon.CobordismProgram.CobordismCategory.ArrowNerve
import Canon.Lemmas.FurtherTheorems.SemisimplicialRealisation.Degeneracies
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

/-!
# Topological categories with free identities

Let the identities of a topological category be an open and closed set of morphisms, and let no
composite of other morphisms be an identity.  The strings of composable morphisms are then obtained
from the strings without identities by adjoining degenerate simplices freely: the nerve is that of
the semisimplicial space of the strings without identities.

## Main definitions

* `ComparisonTheorems.TopologicalCategory.HasFreeIdentities t`: the condition on the identities.
* `ComparisonTheorems.TopologicalCategory.properNerve t`: the semisimplicial space of the strings without
  identities.

## Main results

* `ComparisonTheorems.TopologicalCategory.HasFreeIdentities.nerveIso`: the nerve is the nerve without
  identities with degeneracies.
-/

open CategoryTheory Opposite SemiSimplexCategory FurtherTheorems.SemisimplicialRealisation

noncomputable section

namespace ComparisonTheorems.TopologicalCategory

variable {C : Type} [SmallCategory C]

/-- A morphism is an identity. -/
def IsIdentity (f : Arrow C) : Prop := ∃ x, f = Arrow.mk (𝟙 x)

/-- Composition with an identity on the left. -/
theorem IsIdentity.mk_comp {x y z : C} {f : x ⟶ y} (h : IsIdentity (Arrow.mk f)) (g : y ⟶ z) :
    Arrow.mk (f ≫ g) = Arrow.mk g := by
  obtain ⟨w, h⟩ := h
  obtain rfl : x = w := congrArg (fun f : Arrow C ↦ f.left) h
  obtain rfl : y = x := congrArg (fun f : Arrow C ↦ f.right) h
  rw [(Arrow.mk_inj _ _).1 h, Category.id_comp]

/-- Composition with an identity on the right. -/
theorem IsIdentity.comp_mk {x y z : C} {g : y ⟶ z} (h : IsIdentity (Arrow.mk g)) (f : x ⟶ y) :
    Arrow.mk (f ≫ g) = Arrow.mk f := by
  obtain ⟨w, h⟩ := h
  obtain rfl : y = w := congrArg (fun f : Arrow C ↦ f.left) h
  obtain rfl : z = y := congrArg (fun f : Arrow C ↦ f.right) h
  rw [(Arrow.mk_inj _ _).1 h, Category.comp_id]

section Strings

variable {t : TopologicalSpace (Arrow C)} {n : ℕ}

/-- A string is determined by its composites. -/
theorem strings_ext {F G : Strings t n}
    (h : ∀ (i j : Fin (n + 1)) (h : i ≤ j), F.composite h = G.composite h) : F = G :=
  Arrow.functor_ext fun i j f ↦ h i j (leOfHom f)

variable (F : Strings t n)

/-- The empty composites are identities. -/
theorem isIdentity_composite {i j : Fin (n + 1)} (h : i ≤ j) (hij : i = j) :
    IsIdentity (F.composite h) := by
  subst hij
  exact ⟨_, congrArg Arrow.mk (F.map_id i)⟩

/-- An identity between two objects of a string does not change the composites that begin there. -/
theorem composite_eq_left {i i' j : Fin (n + 1)} (h : i ≤ i') (hj : i' ≤ j)
    (hi : IsIdentity (F.composite h)) :
    F.composite (h.trans hj) = F.composite hj :=
  (congrArg Arrow.mk (F.map_comp (homOfLE h) (homOfLE hj))).trans (hi.mk_comp _)

/-- An identity between two objects of a string does not change the composites that end there. -/
theorem composite_eq_right {i j j' : Fin (n + 1)} (h : j ≤ j') (hi : i ≤ j)
    (hj : IsIdentity (F.composite h)) :
    F.composite (hi.trans h) = F.composite hi :=
  (congrArg Arrow.mk (F.map_comp (homOfLE hi) (homOfLE h))).trans (hj.comp_mk _)

/-- Objects of a string joined by identities give the same composites. -/
theorem composite_eq_of_isIdentity {f : Fin (n + 1) → ℕ}
    (hf : ∀ (i j : Fin (n + 1)) (h : i ≤ j), f i = f j → IsIdentity (F.composite h))
    {i i' j j' : Fin (n + 1)}
    (h : i ≤ j) (h' : i' ≤ j') (hi : f i = f i') (hj : f j = f j') :
    F.composite h = F.composite h' := by
  have hl : ∀ {i i' j}, f i = f i' → ∀ (h : i ≤ j) (h' : i' ≤ j),
      F.composite h = F.composite h' := fun {i i' j} hi h h' ↦ by
    rcases le_total i i' with hii | hii
    · exact composite_eq_left F hii h' (hf _ _ _ hi)
    · exact (composite_eq_left F hii h (hf _ _ _ hi.symm)).symm
  have hr : ∀ {i j j'}, f j = f j' → ∀ (h : i ≤ j) (h' : i ≤ j'),
      F.composite h = F.composite h' := fun {i j j'} hj h h' ↦ by
    rcases le_total j j' with hjj | hjj
    · exact (composite_eq_right F hjj h (hf _ _ _ hj)).symm
    · exact composite_eq_right F hjj h' (hf _ _ _ hj.symm)
  rcases le_total i j' with hij | hij
  · exact (hr hj h hij).trans (hl hi hij h')
  · exact (hl hi h ((h'.trans hij).trans h)).trans (hr hj _ h')

/-- No two objects of the string are joined by an identity. -/
def IsProper : Prop :=
  ∀ i j (h : i < j), ¬ IsIdentity (F.composite h.le)

variable {F}

/-- Strings without identities are no degenerate simplices. -/
theorem IsProper.mem_nonDegenerate (hF : IsProper F) :
    F ∈ (CategoryTheory.nerve C).nonDegenerate n := by
  rintro ⟨m, hm, f, y, rfl⟩
  refine hm.not_ge (@SimplexCategory.len_le_of_mono _ _ f (SimplexCategory.mono_iff_injective.2
    fun i j h ↦ ?_))
  by_contra hne
  wlog hij : i < j generalizing i j
  · exact this j i h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hij) (Ne.symm hne))
  exact hF i j hij (isIdentity_composite (t := t) y (f.toOrderHom.monotone hij.le) h)

/-- The surjection that takes one value twice takes it at neighbours. -/
theorem eq_of_predAbove_eq {i : Fin (n + 1)} {a b : Fin (n + 2)} (h : a < b)
    (hab : i.predAbove a = i.predAbove b) : a = i.castSucc ∧ b = i.succ := by
  have hlt : (a : ℕ) < b := h
  rcases lt_or_ge i.castSucc a with ha | ha <;> rcases lt_or_ge i.castSucc b with hb | hb
  · rw [Fin.predAbove_of_castSucc_lt _ _ ha, Fin.predAbove_of_castSucc_lt _ _ hb] at hab
    exact absurd (Fin.pred_inj.1 hab) h.ne
  · exact absurd (ha.trans h) hb.not_gt
  · rw [Fin.predAbove_of_le_castSucc _ _ ha, Fin.predAbove_of_castSucc_lt _ _ hb, Fin.ext_iff,
      Fin.coe_castPred, Fin.val_pred] at hab
    have ha' : (a : ℕ) ≤ i := ha
    have hb' : (i : ℕ) < b := hb
    exact ⟨Fin.ext (by rw [Fin.val_castSucc]; omega), Fin.ext (by rw [Fin.val_succ]; omega)⟩
  · rw [Fin.predAbove_of_le_castSucc _ _ ha, Fin.predAbove_of_le_castSucc _ _ hb] at hab
    exact absurd (Fin.castPred_inj.1 hab) h.ne

/-- A string with an identity between two neighbours is degenerate. -/
theorem mem_degenerate_of_isIdentity {F : Strings t (n + 1)} {i : Fin (n + 1)}
    (hi : IsIdentity (F.composite (Fin.castSucc_lt_succ (i := i)).le)) :
    F ∈ (CategoryTheory.nerve C).degenerate (n + 1) := by
  rw [SSet.degenerate_eq_iUnion_range_σ]
  refine Set.mem_iUnion.2 ⟨i, (CategoryTheory.nerve C).δ i.castSucc F,
    strings_ext (t := t) fun a b h ↦ ?_⟩
  have hg : ∀ a, i.predAbove (i.castSucc.succAbove (i.predAbove a)) = i.predAbove a := fun a ↦
    congrArg (fun f ↦ f.toOrderHom (i.predAbove a)) (SimplexCategory.δ_comp_σ_self (i := i))
  refine composite_eq_of_isIdentity F (f := fun a ↦ (i.predAbove a : ℕ)) (fun a b h hab ↦ ?_)
    ((Fin.strictMono_succAbove _).monotone (Fin.predAbove_right_monotone i h)) h
      (congrArg Fin.val (hg a)) (congrArg Fin.val (hg b))
  rcases h.eq_or_lt with h' | h'
  · exact isIdentity_composite F h h'
  · obtain ⟨rfl, rfl⟩ := eq_of_predAbove_eq h' (Fin.ext hab)
    exact hi

end Strings

variable (t : TopologicalSpace (Arrow C))

/-- The composites of a string depend continuously on it. -/
theorem continuous_composite {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    @Continuous _ _ _ t fun F : Strings t n ↦ F.composite h :=
  continuous_iInf_dom (i := i) (continuous_iInf_dom (i := j) (continuous_iInf_dom (i := h)
    continuous_induced_dom))

/-- The semisimplicial space of the strings without identities. -/
def properNerve : SemiSimplicialObject TopCat.{0} where
  obj k := TopCat.of {F : Strings t k.unop.len // IsProper F}
  map {k m} φ := TopCat.ofHom ⟨fun F ↦ ⟨(nerve t).map (toSimplexCategory.map φ.unop).op F.1,
    fun i j h ↦ F.2 _ _ ((homEquiv φ.unop).strictMono h)⟩,
      ((ConcreteCategory.hom ((nerve t).map (toSimplexCategory.map
        φ.unop).op)).continuous.comp continuous_subtype_val).subtype_mk _⟩

variable {t} {n : SimplexCategory} {q r : SemiSimplexCategory}

/-- The string with identities of a string without identities and a surjection. -/
def unfold (x : Degenerate (properNerve t) n) : (nerve t).obj (op n) :=
  (nerve t).map x.1.2.1.op x.2.1

/-- The string with the objects `φ i` of a string without identities. -/
theorem unfold_along (φ : n ⟶ toSimplexCategory.obj r) (F : (properNerve t).obj (op r)) :
    unfold (along φ F) = (nerve t).map φ.op F.1 := by
  obtain ⟨p, f, δ, hf, rfl⟩ := exists_comp_eq φ
  rw [along_comp_eq_mk f hf]
  rfl

variable (t) in
/-- The strings without identities, with degeneracies, as strings. -/
def properHom : withDegeneracies (properNerve t) ⟶ nerve t where
  app _ := TopCat.ofHom ⟨unfold, continuous_sigma fun i ↦
    (ConcreteCategory.hom ((nerve t).map i.2.1.op)).continuous.comp continuous_subtype_val⟩
  naturality _ _ α := ConcreteCategory.hom_ext _ _ fun x ↦ unfold_along (α.unop ≫ x.1.2.1) x.2

variable (t) in
/-- The identities are an open and closed set of morphisms, and a morphism is an identity as soon as
a composite that begins with it is one. -/
structure HasFreeIdentities : Prop where
  isClopen : @IsClopen _ t {f : Arrow C | IsIdentity f}
  of_comp : ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z), IsIdentity (Arrow.mk (f ≫ g)) →
    IsIdentity (Arrow.mk f)

namespace HasFreeIdentities

variable (h : HasFreeIdentities t)

include h

/-- Strings that are no degenerate simplices have no identities. -/
theorem isProper {n : ℕ} {F : Strings t n}
    (hF : F ∈ (CategoryTheory.nerve C).nonDegenerate n) : IsProper F := fun i j hij hid ↦ by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
  obtain ⟨i, rfl⟩ := i.exists_castSucc_eq.2 (Fin.ne_last_of_lt hij)
  refine hF (mem_degenerate_of_isIdentity (i := i) (h.of_comp _
    (F.map (homOfLE (Fin.castSucc_lt_iff_succ_le.1 hij))) ?_))
  rwa [← F.map_comp]

/-- Every string comes from exactly one string without identities. -/
theorem bijective_unfold (n : SimplexCategory) : Function.Bijective (unfold (t := t) (n := n)) := by
  induction n using SimplexCategory.rec with | _ n =>
  refine ⟨?_, fun F ↦ ?_⟩
  · rintro ⟨⟨⟨m⟩, f, hf⟩, F⟩ ⟨⟨⟨m'⟩, f', hf'⟩, F'⟩ hFF
    have hF := IsProper.mem_nonDegenerate F.2
    have hF' := IsProper.mem_nonDegenerate F'.2
    obtain rfl : m = m' := @SSet.unique_nonDegenerate_dim (CategoryTheory.nerve C) n _ m m' f hf
      ⟨F.1, hF⟩ rfl f' hf' ⟨F'.1, hF'⟩ hFF
    obtain rfl : f = f' := @SSet.unique_nonDegenerate_map (CategoryTheory.nerve C) n _ m f hf
      ⟨F.1, hF⟩ rfl f' ⟨F'.1, hF'⟩ hFF
    have hFF' := @SSet.unique_nonDegenerate_simplex (CategoryTheory.nerve C) n _ m f hf
      ⟨F.1, hF⟩ rfl f ⟨F'.1, hF'⟩ hFF
    obtain rfl : F = F' := Subtype.ext (congrArg (fun z ↦ z.1) hFF')
    rfl
  · obtain ⟨m, f, hf, F, rfl⟩ := SSet.exists_nonDegenerate (CategoryTheory.nerve C) F
    exact ⟨⟨⟨⟨m⟩, f, hf⟩, F.1, h.isProper F.2⟩, rfl⟩

/-- The strings with identities at given places form an open set, and the strings without these
identities depend continuously on them. -/
theorem isOpenMap_unfold (n : SimplexCategory) : IsOpenMap (unfold (t := t) (n := n)) := by
  refine isOpenMap_sigma.2 fun ⟨q, f, hf⟩ U hU ↦ ?_
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨⟨s, hs⟩⟩ := isSplitEpi_of_epi f
  have hfs : ∀ b, f.toOrderHom (s.toOrderHom b) = b := fun b ↦
    congrArg (fun g ↦ g.toOrderHom b) hs
  have hsf : ∀ F, (nerve t).map s.op ((nerve t).map f.op F) = F := fun F ↦ by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hs, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  have key : (fun F ↦ unfold ⟨⟨q, f, hf⟩, F⟩) '' (Subtype.val ⁻¹' V) =
      {F : Strings t n.len | ∀ p : {p : Fin (n.len + 1) × Fin (n.len + 1) // p.1 ≤ p.2},
        IsIdentity (F.composite p.2) ↔ f.toOrderHom p.1.1 = f.toOrderHom p.1.2} ∩
          (nerve t).map s.op ⁻¹' V := by
    refine Set.Subset.antisymm ?_ fun F ⟨hF, hFV⟩ ↦ ?_
    · rintro _ ⟨F, hF, rfl⟩
      refine ⟨fun p ↦ ⟨fun hp ↦ ?_,
        isIdentity_composite (t := t) F.1 (f.toOrderHom.monotone p.2)⟩, ?_⟩
      · by_contra hne
        exact F.2 _ _ (lt_of_le_of_ne (f.toOrderHom.monotone p.2) hne) hp
      · exact (congrArg (· ∈ V) (hsf F.1)).mpr hF
    · refine ⟨⟨(nerve t).map s.op F, fun i j hij hid ↦ hij.ne ?_⟩, hFV,
        strings_ext (t := t) fun a b h ↦ ?_⟩
      · rw [← hfs i, ← hfs j]
        exact (hF ⟨(s.toOrderHom i, s.toOrderHom j), s.toOrderHom.monotone hij.le⟩).1 hid
      · exact composite_eq_of_isIdentity F (f := fun a ↦ (f.toOrderHom a : ℕ))
          (fun a b hab h ↦ (hF ⟨(a, b), hab⟩).2 (Fin.ext h))
            (s.toOrderHom.monotone (f.toOrderHom.monotone h)) h (congrArg Fin.val (hfs _))
              (congrArg Fin.val (hfs _))
  rw [key]
  refine IsOpen.inter ?_ (hV.preimage (ConcreteCategory.hom ((nerve t).map s.op)).continuous)
  rw [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun p ↦ ?_
  by_cases hp : f.toOrderHom p.1.1 = f.toOrderHom p.1.2
  · exact (congrArg IsOpen (Set.ext fun F ↦ iff_true_right hp)).mpr
      (h.isClopen.2.preimage (continuous_composite t p.2))
  · exact (congrArg IsOpen (Set.ext fun F ↦ iff_false_right hp)).mpr
      (h.isClopen.1.isOpen_compl.preimage (continuous_composite t p.2))

/-- **The nerve is the nerve without identities with degeneracies.** -/
def nerveIso : withDegeneracies (properNerve t) ≅ nerve t :=
  have (n : SimplexCategoryᵒᵖ) : IsIso ((properHom t).app n) :=
    TopCat.isIso_of_bijective_of_isOpenMap _ (h.bijective_unfold n.unop) (h.isOpenMap_unfold n.unop)
  have := NatIso.isIso_of_isIso_app (properHom t)
  asIso (properHom t)

end HasFreeIdentities

end ComparisonTheorems.TopologicalCategory
