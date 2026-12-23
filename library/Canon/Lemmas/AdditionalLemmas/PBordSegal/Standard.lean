import Canon.Lemmas.AdditionalLemmas.PBordSegal.Straighten

/-!
# Families of embedded bordisms with fixed intervals

The families of embedded bordisms with fixed separated intervals which do not change along the
interiors of their intervals in one direction.

## Main definitions

* `AdditionalLemmas.PBordSegal.standard`: the simplicial subset of these families.

## Main results

* `AdditionalLemmas.PBordSegal.isWeakEquivalence_standard`: its inclusion is a weak equivalence.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Set

namespace AdditionalLemmas.PBordSegal

variable {r n d l m : ℕ} {k : Fin d → ℕ}

/-- The family does not change along the interiors of its intervals in the direction `i`. -/
def IsProduct (i : Fin d) (σ : PBordSimplex r n d k l) : Prop :=
  ∀ c, ∀ x ∈ σ.M, ∀ t, x.2.1 i ∈ Ioo ((σ.I i).a c x.2.2) ((σ.I i).b c x.2.2) →
    t ∈ Ioo ((σ.I i).a c x.2.2) ((σ.I i).b c x.2.2) →
      (x.1, Function.update x.2.1 i t, x.2.2) ∈ σ.M

/-- The families with the fixed intervals `J` that do not change along the interiors of the
intervals in the direction `i`. -/
def standard (r n : ℕ) (i : Fin d) (K : (Fin d → SimplexCategory)ᵒᵖ)
    (J : ∀ j, IntSimplex (K.unop j).len 0) : ((PBordV r n d).obj K).Subcomplex where
  obj L := {σ : PBordSimplex r n d (fun j => (K.unop j).len) L.unop.len |
    σ.I = (fun j => (J j).spatial fun _ => 0) ∧ IsProduct i σ}
  map {L L'} f := by
    rintro (σ : PBordSimplex r n d _ _) ⟨hI, hσ⟩
    refine ⟨funext fun j => ?_, fun c x hx t => hσ c _ hx t⟩
    change (σ.I j).spatial _ = _
    rw [hI, ← IntSimplex.spatial_comp]
    rfl

/-- A point of a pulled back family moves along the `i`-th coordinate if its image does. -/
theorem update_mem_change {i : Fin d} {σ : PBordSimplex r n d k l} {k' : Fin d → ℕ}
    {K : ∀ j, IntSimplex (k' j) l} {φ : Fin d → ℝ → ExtSimplex l → ℝ}
    {h : IsChange i σ.I K φ fun _ s => s} {x : Total r d l} (hx : x ∈ (change σ h).M) {t : ℝ}
    (ht : t ∈ Ioo ((K i).a 0 x.2.2) ((K i).b (Fin.last _) x.2.2))
    (hxt : (x.1, Function.update (fun j => φ j (x.2.1 j) x.2.2) i (φ i t x.2.2), x.2.2) ∈ σ.M) :
    (x.1, Function.update x.2.1 i t, x.2.2) ∈ (change σ h).M := by
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      simpa using ht
    · simpa [hj] using hx.1 j
  · rwa [← funext fun j => Function.apply_update (fun j y => φ j y x.2.2) x.2.1 i t j] at hxt

/-! ### The move to fixed intervals -/

section Straighten

variable {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ) (i : Fin d)
  {F : ∀ j, IntSimplex (k j) l} (hF : ∀ j, IsSeparated (F j)) (σ : PBordSimplex r n d k l)

/-- The move of a family to the intervals `F`, in all directions. -/
noncomputable def straighten : PBordSimplex r n d k l :=
  change σ (isChange_of_isMove (fun j => isMove_height hτ (σ.I j) (F j) (hF j)) i)

/-- The move begins with the family itself. -/
theorem straighten_zero : straighten (ExtSimplex.isSmooth_const 0) i hF σ = σ :=
  change_eq_self (funext fun j => IntSimplex.ext
    (funext fun c => funext fun s => by
      simp [moving, mix, Real.smoothTransition.zero_of_nonpos])
    (funext fun c => funext fun s => by
      simp [moving, mix, Real.smoothTransition.zero_of_nonpos]))
    fun j x s => by simp [height, Real.smoothTransition.zero_of_nonpos]

/-- The move ends with the intervals `F`. -/
theorem moving_one {k : ℕ} (I J : IntSimplex k l) :
    moving (ExtSimplex.isSmooth_const 1) I J = J :=
  IntSimplex.ext
    (funext fun c => funext fun s => by
      norm_num [moving, mix, Real.smoothTransition.one_of_one_le])
    (funext fun c => funext fun s => by
      norm_num [moving, mix, Real.smoothTransition.one_of_one_le])

/-- At the end the coordinate has moved to the stairs with the steps `F`. -/
theorem height_one {k : ℕ} (I J : IntSimplex k l) (x : ℝ) (s : ExtSimplex l) :
    height (ExtSimplex.isSmooth_const 1) I J x s =
      stairs (J.a · s) (J.b · s) (fun c => dividingPoint I (c + 1) (k + 2) c s) x := by
  norm_num [height, steps, mix, Real.smoothTransition.one_of_one_le]

/-- At the end of the move the family does not change along the interiors of its intervals. -/
theorem isProduct_straighten_one :
    IsProduct i (straighten (ExtSimplex.isSmooth_const 1) i hF σ) := by
  intro c x hx t hxc ht
  refine update_mem_change hx ⟨((IntSimplex.a_mono _ _ _ (Fin.zero_le _) _).trans_lt ht.1),
    ht.2.trans_le (IntSimplex.b_mono _ _ _ (Fin.le_last _) _)⟩ ?_
  have e : ∀ y ∈ Ioo ((F i).a c x.2.2) ((F i).b c x.2.2),
      height (ExtSimplex.isSmooth_const 1) (σ.I i) (F i) y x.2.2 =
        dividingPoint (σ.I i) (c + 1) (k i + 2) c x.2.2 := fun y hy => by
    rw [height_one]
    exact stairs_eq (fun c => ((F i).lt c _).le) (fun c => hF i _ _ c.castSucc_lt_succ _)
      (Ioo_subset_Icc_self hy)
  have hI : (straighten (ExtSimplex.isSmooth_const 1) i hF σ).I i = F i := moving_one _ _
  rw [hI] at hxc ht
  rw [e t ht, ← e _ hxc, Function.update_eq_self i]
  exact hx.2

/-- The move depends on the intervals `F` alone. -/
theorem straighten_congr {F' : ∀ j, IntSimplex (k j) l} (hF' : ∀ j, IsSeparated (F' j))
    (h : F = F') : straighten hτ i hF σ = straighten hτ i hF' σ := by
  subst h
  rfl

/-- The move is natural in the parameters. -/
theorem spatial_straighten (f : Fin (m + 1) → Fin (l + 1)) {F' : ∀ j, IntSimplex (k j) m}
    (hF' : ∀ j, IsSeparated (F' j)) (h : (fun j => (F j).spatial f) = F') :
    (straighten hτ i hF σ).spatial f = straighten (hτ.comp_map f) i hF' (σ.spatial f) := by
  subst h
  exact PBordSimplex.ext rfl rfl

end Straighten

/-! ### The move to stairs -/

section Flatten

variable {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ) (i : Fin d)
  (σ : PBordSimplex r n d k l) (hσ : ∀ j, IsSeparated (σ.I j))

/-- The move of a family with separated intervals to a family that does not change along them. -/
noncomputable def flatten : PBordSimplex r n d k l :=
  change σ (isChange_of_isMove (fun j => isMove_flatten hτ (hσ j)) i)

/-- The move is natural in the parameters. -/
theorem spatial_flatten (f : Fin (m + 1) → Fin (l + 1)) : (flatten hτ i σ hσ).spatial f =
    flatten (hτ.comp_map f) i (σ.spatial f) fun j => (hσ j).spatial f :=
  PBordSimplex.ext rfl rfl

/-- The move begins with the family itself. -/
theorem flatten_zero : flatten (ExtSimplex.isSmooth_const 0) i σ hσ = σ :=
  change_eq_self rfl fun j x s => by simp [Real.smoothTransition.zero]

/-- The move ends like the move to the intervals of the family. -/
theorem flatten_one : flatten (ExtSimplex.isSmooth_const 1) i σ hσ =
    straighten (ExtSimplex.isSmooth_const 1) i hσ σ :=
  change_congr (funext fun j => (moving_one _ _).symm)
    (funext fun j => funext fun x => funext fun s => by
      rw [height_one]
      simp [Real.smoothTransition.one]) rfl

/-- The move keeps families that do not change along the interiors of their intervals. -/
theorem IsProduct.flatten (h : IsProduct i σ) : IsProduct i (flatten hτ i σ hσ) := by
  intro c x hx t hxc ht
  have e : ∀ y ∈ Ioo ((σ.I i).a c x.2.2) ((σ.I i).b c x.2.2),
      (1 - Real.smoothTransition (τ x.2.2)) * y + Real.smoothTransition (τ x.2.2) *
        stairs ((σ.I i).a · x.2.2) ((σ.I i).b · x.2.2)
          (fun c => dividingPoint (σ.I i) (c + 1) (k i + 2) c x.2.2) y ∈
            Ioo ((σ.I i).a c x.2.2) ((σ.I i).b c x.2.2) := fun y hy => by
    rw [stairs_eq (fun c => ((σ.I i).lt c _).le) (fun c => hσ i _ _ c.castSucc_lt_succ _)
      (Ioo_subset_Icc_self hy)]
    exact convex_Ioo _ _ hy (dividingPoint_mem _ (by omega) (by omega) c _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
      (sub_add_cancel _ _)
  exact update_mem_change hx ⟨((IntSimplex.a_mono _ _ _ (Fin.zero_le _) _).trans_lt ht.1),
    ht.2.trans_le (IntSimplex.b_mono _ _ _ (Fin.le_last _) _)⟩ (h c _ hx.2 _ (e _ hxc) (e t ht))

end Flatten

/-! ### The inclusion of the families with fixed intervals -/

variable (i : Fin d) (K : (Fin d → SimplexCategory)ᵒᵖ) (J : ∀ j, IntSimplex (K.unop j).len 0)
  (hJ : ∀ j, IsSeparated (J j))

/-- Every family of bordisms is moved to the fixed intervals `J`. -/
noncomputable def toStandard : (PBordV r n d).obj K ⟶ (standard r n i K J : SSet.{0}) where
  app L := TypeCat.ofHom fun σ => ⟨straighten (ExtSimplex.isSmooth_const 1) i
    (fun j => (hJ j).spatial fun _ => 0) σ, funext fun j => moving_one _ _,
      isProduct_straighten_one i _ σ⟩
  naturality L L' f := by
    ext σ : 3
    exact Subtype.ext (spatial_straighten (ExtSimplex.isSmooth_const 1) i
      (fun j => (hJ j).spatial fun _ => 0) σ f.unop.toOrderHom
      (fun j => (hJ j).spatial fun _ => 0) (funext fun j => ((J j).spatial_comp _ _).symm)).symm

include hJ in
/-- **The families with fixed separated intervals** include into all families by a weak
equivalence. -/
theorem isWeakEquivalence_standard : IsWeakEquivalence (standard r n i K J).ι := by
  refine isWeakEquivalence_of_homotopyInverse _ (toStandard i K J hJ) ?_ ?_
  · have hσ : ∀ {L : SimplexCategoryᵒᵖ} (σ : (standard r n i K J : SSet.{0}).obj L) (j : Fin d),
        IsSeparated (σ.1.I j) := fun σ j => by
      rw [σ.2.1]
      exact (hJ j).spatial _
    refine (mk_eq_mk_of_smooth (A := standard r n i K J) (B := standard r n i K J)
      (fun {L} σ τ hτ => ⟨flatten hτ i σ.1 (hσ σ), σ.2.1, σ.2.2.flatten hτ i _ _⟩)
      (fun f σ τ hτ => Subtype.ext (spatial_flatten hτ i σ.1 (hσ σ) f.unop.toOrderHom))
      (fun σ => Subtype.ext (flatten_zero i σ.1 (hσ σ))) fun {L} σ => Subtype.ext ?_).symm
    exact (flatten_one i σ.1 (hσ σ)).trans (straighten_congr _ i _ σ.1
      (fun j => (hJ j).spatial fun _ => 0) σ.2.1)
  · exact (mk_eq_mk_of_smooth (A := (PBordV r n d).obj K) (B := (PBordV r n d).obj K)
      (fun {L} σ τ hτ => straighten hτ i (fun j => (hJ j).spatial fun _ => 0) σ)
      (fun f σ τ hτ => spatial_straighten hτ i _ σ f.unop.toOrderHom _
        (funext fun j => ((J j).spatial_comp _ _).symm))
      (fun σ => straighten_zero i _ σ) fun σ => rfl).symm

end AdditionalLemmas.PBordSegal
