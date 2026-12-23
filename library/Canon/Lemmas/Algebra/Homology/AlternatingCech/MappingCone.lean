import Canon.Lemmas.Algebra.Homology.AlternatingCech.Cochains
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift

/-!
# Total alternating Čech complexes of mapping cones and of homotopic maps

The total complex of the system of mapping cones of a map of systems is the mapping cone of the
map of total complexes, and homotopies that commute with the transition maps pass to total
complexes.

## Main results

* `CategoryTheory.AlternatingCech.mappingConeIso`: the comparison of cones.
* `CategoryTheory.AlternatingCech.mapTotalHomotopy`: the induced homotopy.
-/

universe w v u

open CategoryTheory Limits CochainComplex.HomComplex

noncomputable section

namespace CategoryTheory.AlternatingCech

open CochainComplex (mappingCone)

variable {ι : Type w} [LinearOrder ι] {A : Type u} [Category.{v} A] [Preadditive A]
  [HasFiniteProducts A] [HasBinaryBiproducts A] {F G : Finset ι ⥤ CochainComplex A ℤ} (α : F ⟶ G)
  {U : Finset (Finset ι)} (hU : IsUpperFamily U)

/-- The system of mapping cones of a map of systems. -/
def coneSystem : Finset ι ⥤ CochainComplex A ℤ where
  obj s := mappingCone (α.app s)
  map {s t} f := CochainComplex.mappingCone.map _ _ (F.map f) (G.map f) (α.naturality f).symm
  map_id s := by
    ext n
    apply CochainComplex.mappingCone.ext_from _ (n + 1) n rfl
    · simp [CochainComplex.mappingCone.map]
    · simp [CochainComplex.mappingCone.map]
  map_comp f g := by
    ext n
    apply CochainComplex.mappingCone.ext_from _ (n + 1) n rfl
    · simp [CochainComplex.mappingCone.map]
    · simp [CochainComplex.mappingCone.map]

/-- The inclusion of the second system into the cones. -/
def coneInr : G ⟶ coneSystem α where
  app s := CochainComplex.mappingCone.inr (α.app s)
  naturality s t f := by
    ext n
    simp [coneSystem, CochainComplex.mappingCone.map]

/-- The inclusions of the first system into the cones, as cochains. -/
def inlFamily (s : Finset ι) : Cochain (F.obj s) ((coneSystem α).obj s) (-1) :=
  CochainComplex.mappingCone.inl (α.app s)

/-- The projections of the cones to the first system, as cochains. -/
def fstFamily (s : Finset ι) : Cochain ((coneSystem α).obj s) (F.obj s) 1 :=
  (CochainComplex.mappingCone.fst (α.app s)).1

/-- The projections of the cones to the second system, as cochains. -/
def sndFamily (s : Finset ι) : Cochain ((coneSystem α).obj s) (G.obj s) 0 :=
  CochainComplex.mappingCone.snd (α.app s)

omit [LinearOrder ι] [HasFiniteProducts A] in
lemma isNaturalFamily_inl :
    IsNaturalFamily (inlFamily α) := by
  intro s t h p q hpq
  simp [inlFamily, coneSystem, FinsetComplex.trans, CochainComplex.mappingCone.map]

omit [LinearOrder ι] [HasFiniteProducts A] in
lemma isNaturalFamily_fst :
    IsNaturalFamily (fstFamily α) := by
  intro s t h p q hpq
  apply CochainComplex.mappingCone.ext_from _ q p hpq
  · simp [fstFamily, coneSystem, FinsetComplex.trans, CochainComplex.mappingCone.map]
  · simp [fstFamily, coneSystem, FinsetComplex.trans, CochainComplex.mappingCone.map]

omit [LinearOrder ι] [HasFiniteProducts A] in
lemma isNaturalFamily_snd :
    IsNaturalFamily (sndFamily α) := by
  intro s t h p q hpq
  obtain rfl : p = q := by omega
  apply CochainComplex.mappingCone.ext_from _ (p + 1) p rfl
  · simp [sndFamily, coneSystem, FinsetComplex.trans, CochainComplex.mappingCone.map]
  · simp [sndFamily, coneSystem, FinsetComplex.trans, CochainComplex.mappingCone.map]

/-- The total cochain of the inclusions of the first system. -/
abbrev totalInl : Cochain ((totalFunctor hU).obj F) ((totalFunctor hU).obj (coneSystem α)) (-1) :=
  totalCochain hU (inlFamily α)

/-- The total cochain of the projections to the first system. -/
abbrev totalFst : Cochain ((totalFunctor hU).obj (coneSystem α)) ((totalFunctor hU).obj F) 1 :=
  totalCochain hU (fstFamily α)

/-- The total cochain of the projections to the second system. -/
abbrev totalSnd : Cochain ((totalFunctor hU).obj (coneSystem α)) ((totalFunctor hU).obj G) 0 :=
  totalCochain hU (sndFamily α)

lemma totalInl_comp_totalFst :
    (totalInl α hU).comp (totalFst α hU) (neg_add_cancel 1) = Cochain.ofHom (𝟙 _) := by
  unfold totalInl totalFst
  rw [← (totalFunctor hU).map_id, ← totalCochain_ofHom, totalCochain_comp]
  congr 1
  funext s
  exact CochainComplex.mappingCone.inl_fst _

lemma totalInl_comp_totalSnd :
    (totalInl α hU).comp (totalSnd α hU) (add_zero (-1)) = 0 := by
  unfold totalInl totalSnd
  rw [totalCochain_comp, ← totalCochain_zero hU]
  congr 1
  funext s
  exact CochainComplex.mappingCone.inl_snd _

lemma totalInr_comp_totalFst :
    (Cochain.ofHom ((totalFunctor hU).map (coneInr α))).comp (totalFst α hU) (zero_add 1) = 0 := by
  unfold totalFst
  rw [← totalCochain_ofHom, totalCochain_comp, ← totalCochain_zero hU]
  congr 1
  funext s
  exact CochainComplex.mappingCone.inr_fst _

lemma totalInr_comp_totalSnd :
    (Cochain.ofHom ((totalFunctor hU).map (coneInr α))).comp (totalSnd α hU) (zero_add 0) =
      Cochain.ofHom (𝟙 _) := by
  unfold totalSnd
  rw [← (totalFunctor hU).map_id, ← totalCochain_ofHom, ← totalCochain_ofHom, totalCochain_comp]
  congr 1
  funext s
  exact CochainComplex.mappingCone.inr_snd _

lemma totalFst_totalSnd_sum :
    (totalFst α hU).comp (totalInl α hU) (add_neg_cancel 1) +
      (totalSnd α hU).comp (Cochain.ofHom ((totalFunctor hU).map (coneInr α))) (add_zero 0) =
        Cochain.ofHom (𝟙 _) := by
  unfold totalFst totalSnd totalInl
  rw [← (totalFunctor hU).map_id, ← totalCochain_ofHom, ← totalCochain_ofHom, totalCochain_comp,
    totalCochain_comp, ← totalCochain_add]
  congr 1
  funext s
  exact CochainComplex.mappingCone.id _

/-- The comparison from the mapping cone of total complexes. -/
def fromMappingCone :
    mappingCone ((totalFunctor hU).map α) ⟶ (totalFunctor hU).obj (coneSystem α) :=
  CochainComplex.mappingCone.desc _ (totalInl α hU) ((totalFunctor hU).map (coneInr α)) (by
    rw [δ_totalCochain hU (neg_add_cancel 1) _ (isNaturalFamily_inl α), ← Functor.map_comp,
      ← totalCochain_ofHom]
    congr 1
    funext s
    exact CochainComplex.mappingCone.δ_inl _)

/-- The comparison to the mapping cone of total complexes. -/
def toMappingCone :
    (totalFunctor hU).obj (coneSystem α) ⟶ mappingCone ((totalFunctor hU).map α) :=
  CochainComplex.mappingCone.lift _
    (Cocycle.mk (totalFst α hU) 2 (by norm_num) (by
      rw [δ_totalCochain hU (by norm_num) _ (isNaturalFamily_fst α), ← totalCochain_zero hU]
      congr 1
      funext s
      exact Cocycle.δ_eq_zero _ 2))
    (totalSnd α hU) (by
      change δ 0 1 (totalSnd α hU) + (totalFst α hU).comp _ _ = 0
      rw [δ_totalCochain hU (zero_add 1) _ (isNaturalFamily_snd α), ← totalCochain_ofHom,
        totalCochain_comp, ← totalCochain_add, ← totalCochain_zero hU]
      congr 1
      funext s
      change δ 0 1 (CochainComplex.mappingCone.snd (α.app s)) +
        (CochainComplex.mappingCone.fst (α.app s)).1.comp _ _ = 0
      rw [CochainComplex.mappingCone.δ_snd]
      exact neg_add_cancel _)

/-- **The total complex of mapping cones is the mapping cone of total complexes.** -/
def mappingConeIso :
    (totalFunctor hU).obj (coneSystem α) ≅ mappingCone ((totalFunctor hU).map α) where
  hom := toMappingCone α hU
  inv := fromMappingCone α hU
  hom_inv_id := by
    ext n
    rw [HomologicalComplex.comp_f, toMappingCone, fromMappingCone,
      CochainComplex.mappingCone.lift_desc_f _ _ _ _ _ _ _ n (n + 1) rfl, HomologicalComplex.id_f]
    have h := congrArg (fun z : Cochain _ _ 0 ↦ z.v n n (add_zero n)) (totalFst_totalSnd_sum α hU)
    simp only [Cochain.add_v, Cochain.ofHom_v, HomologicalComplex.id_f] at h
    rw [Cochain.comp_v _ _ (add_neg_cancel 1) n (n + 1) n rfl (by omega),
      Cochain.comp_v _ _ (add_zero 0) n n n (add_zero n) (add_zero n), Cochain.ofHom_v] at h
    exact h
  inv_hom_id := by
    ext n
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
    have h₁ := congrArg (fun z : Cochain _ _ 0 ↦ z.v (n + 1) (n + 1) (add_zero _))
      (totalInl_comp_totalFst α hU)
    have h₂ := congrArg (fun z : Cochain _ _ (-1) ↦ z.v (n + 1) n (by omega))
      (totalInl_comp_totalSnd α hU)
    have h₃ := congrArg (fun z : Cochain _ _ 1 ↦ z.v n (n + 1) rfl)
      (totalInr_comp_totalFst α hU)
    have h₄ := congrArg (fun z : Cochain _ _ 0 ↦ z.v n n (add_zero n))
      (totalInr_comp_totalSnd α hU)
    simp only [Cochain.ofHom_v, Cochain.zero_v, HomologicalComplex.id_f] at h₁ h₂ h₃ h₄
    rw [Cochain.comp_v _ _ (neg_add_cancel 1) (n + 1) n (n + 1) (by omega) rfl] at h₁
    rw [Cochain.comp_v _ _ (add_zero (-1)) (n + 1) n n (by omega) (add_zero n)] at h₂
    rw [Cochain.comp_v _ _ (zero_add 1) n n (n + 1) (add_zero n) rfl, Cochain.ofHom_v] at h₃
    rw [Cochain.comp_v _ _ (zero_add 0) n n n (add_zero n) (add_zero n), Cochain.ofHom_v] at h₄
    apply CochainComplex.mappingCone.ext_from _ (n + 1) n rfl <;>
      apply CochainComplex.mappingCone.ext_to _ n (n + 1) rfl
    all_goals simp [fromMappingCone, toMappingCone, h₁, h₂, h₃, h₄]

/-- **A homotopy commuting with the transition maps passes to total complexes.** -/
def mapTotalHomotopy {β : F ⟶ G} (h : ∀ s, Homotopy (α.app s) (β.app s))
    (hh : IsNaturalFamily (F := F) (G := G) fun s ↦ Cochain.ofHomotopy (h s)) :
    Homotopy ((totalFunctor hU).map α) ((totalFunctor hU).map β) :=
  (Cochain.equivHomotopy _ _).symm ⟨totalCochain hU fun s ↦ Cochain.ofHomotopy (h s), by
    rw [δ_totalCochain hU (neg_add_cancel 1) _ hh, ← totalCochain_ofHom, ← totalCochain_ofHom,
      ← totalCochain_add]
    congr 1
    funext s
    rw [δ_ofHomotopy, sub_add_cancel]⟩

end CategoryTheory.AlternatingCech
