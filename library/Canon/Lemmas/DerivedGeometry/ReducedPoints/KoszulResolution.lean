import Canon.Lemmas.DerivedGeometry.Cells.Factorization
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulDiscrete
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulFilling
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Resolutions of the ordinary quotients by powers

Let `A` be connective without higher homology, with Noetherian `H₀`, and `l` a list of `r` cycles
of degree zero. Factor the map from each Koszul algebra `F n` of the `n`th powers to its `H₀`,
the ordinary quotient `Q n`, as a cell extension `E n` and an acyclic surjection. As the positive
homology of `F` is pro-zero there are stages `ν 0 < ν 1 < ⋯` with maps `E (ν (j + 1)) → F (ν j)`
over the transition maps, so the resolutions form a strict tower interleaved with that of the
Koszul algebras, and maps out of it fill spheres eventually as those out of the Koszul algebras
do: the colimit of the mapping spaces out of resolutions of the `Q n` consists of the components
of the mapping space out of `A` where the cycles are nilpotent.

## Main definitions

* `CommDGAlgCat.resolutionTower hA hH l`, with `resolutionBase` and `resolutionProj`.

## Main results

* `CommDGAlgCat.exists_vertex_fill_resolutionTower`, `CommDGAlgCat.exists_fill_resolutionTower`.
-/

universe u

open CategoryTheory Opposite Simplicial DerivedGeometry

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k}
  (hA : ∀ i : ℤ, i < 0 → ∀ a ∈ A.obj.deg i, a = 0)
  (hH : ∀ q : ℤ, 0 < q → homogeneousCycles A q ≤ homogeneousBoundaries A q)
  (l : List (zeroCycles A))

/-- The cell extension of a Koszul algebra resolving its `H₀`. -/
noncomputable abbrev koszulExtension (n : ℕ) : CellExtension ((koszulStage l).tower.obj (op n)) :=
  CellExtension.Factorization.extension ((koszulToHomology hA l).app (op n))

/-- The acyclic surjection to the `H₀`. -/
noncomputable abbrev koszulProj (n : ℕ) :
    (koszulExtension hA l n).total ⟶ (homologyTower (koszulStage l).tower).obj (op n) :=
  CellExtension.Factorization.proj ((koszulToHomology hA l).app (op n))

variable [IsNoetherianRing A.zeroHomology]

include hH in
/-- Resolutions of a later quotient map to an earlier Koszul algebra. -/
theorem exists_stage_lift (n : ℕ) :
    ∃ m, ∃ h : n < m, ∃ γ : (koszulExtension hA l m).total ⟶ (koszulStage l).tower.obj (op n),
      (koszulExtension hA l m).incl ≫ γ = towerMap (koszulStage l).tower h.le ∧
        γ ≫ (koszulToHomology hA l).app (op n) =
          koszulProj hA l m ≫ towerMap (homologyTower (koszulStage l).tower) h.le := by
  obtain ⟨m, h, hlift⟩ := exists_eventual_lift (koszulToHomology hA l)
    (fun n => koszulStage_eq_zero_of_neg hA l (op n))
    (fun n i c hc => exists_toHomologyAlgebra_eq _ i c hc) (r := l.length + 1)
    (fun q _ => isKernelProZero_koszulStage hA hH l q)
    (fun n q hq => exists_primitive_koszulStage hA hH l n q hq) (n + 1)
  obtain ⟨γ, hγ, hγφ⟩ := hlift _ (koszulProj hA l m) (CellExtension.Factorization.incl_proj _)
  refine ⟨m, h, γ ≫ towerMap _ n.le_succ, ?_, ?_⟩
  · rw [← Category.assoc, hγ, ← Functor.map_comp]
    rfl
  · rw [Category.assoc, (koszulToHomology hA l).naturality, ← Category.assoc, hγφ, Category.assoc,
      ← Functor.map_comp]
    rfl

/-- A stage whose resolution maps to the Koszul algebra of `n`. -/
noncomputable def nextStage (n : ℕ) : ℕ :=
  (exists_stage_lift hA hH l n).choose

/-- The next stage is later. -/
theorem lt_nextStage (n : ℕ) : n < nextStage hA hH l n :=
  (exists_stage_lift hA hH l n).choose_spec.choose

/-- The stages of the resolutions. -/
noncomputable def resolutionStage (j : ℕ) : ℕ :=
  Nat.rec 0 (fun _ n => nextStage hA hH l n) j

/-- The stages increase. -/
theorem resolutionStage_strictMono : StrictMono (resolutionStage hA hH l) :=
  strictMono_nat_of_lt_succ fun _ => lt_nextStage hA hH l _

/-- The map from the next resolution to a Koszul algebra. -/
noncomputable def stageLift (j : ℕ) :
    (koszulExtension hA l (resolutionStage hA hH l (j + 1))).total ⟶
      (koszulStage l).tower.obj (op (resolutionStage hA hH l j)) :=
  (exists_stage_lift hA hH l (resolutionStage hA hH l j)).choose_spec.choose_spec.choose

/-- The map from the next resolution extends the transition map. -/
@[reassoc]
theorem incl_stageLift (j : ℕ) :
    (koszulExtension hA l (resolutionStage hA hH l (j + 1))).incl ≫ stageLift hA hH l j =
      towerMap (koszulStage l).tower
        ((resolutionStage_strictMono hA hH l).monotone j.le_succ) :=
  (exists_stage_lift hA hH l (resolutionStage hA hH l j)).choose_spec.choose_spec.choose_spec.1

/-- The map from the next resolution is over the quotients. -/
theorem stageLift_app (j : ℕ) :
    stageLift hA hH l j ≫ (koszulToHomology hA l).app (op (resolutionStage hA hH l j)) =
      koszulProj hA l _ ≫ towerMap (homologyTower (koszulStage l).tower)
        ((resolutionStage_strictMono hA hH l).monotone j.le_succ) :=
  (exists_stage_lift hA hH l (resolutionStage hA hH l j)).choose_spec.choose_spec.choose_spec.2

/-- The indices of the stages, as a functor. -/
noncomputable abbrev resolutionIndex : ℕᵒᵖ ⥤ ℕᵒᵖ :=
  (resolutionStage_strictMono hA hH l).monotone.functor.op

/-- **The strict tower of resolutions of the ordinary quotients.** -/
noncomputable def resolutionTower : ℕᵒᵖ ⥤ CommDGAlgCat.{u} k :=
  Functor.ofOpSequence (X := fun j => (koszulExtension hA l (resolutionStage hA hH l j)).total)
    fun j => stageLift hA hH l j ≫ (koszulExtension hA l _).incl

/-- The inclusions of the Koszul algebras in their resolutions. -/
noncomputable def resolutionIncl :
    resolutionIndex hA hH l ⋙ (koszulStage l).tower ⟶ resolutionTower hA hH l :=
  NatTrans.ofOpSequence (fun j => (koszulExtension hA l (resolutionStage hA hH l j)).incl)
    fun j => ((congrArg (_ ≫ ·) (Functor.ofOpSequence_map_homOfLE_succ _ j)).trans
      (incl_stageLift_assoc hA hH l j _)).symm

/-- The maps of the resolutions to the quotients. -/
noncomputable def resolutionProj :
    resolutionTower hA hH l ⟶
      resolutionIndex hA hH l ⋙ homologyTower (koszulStage l).tower :=
  NatTrans.ofOpSequence (fun j => koszulProj hA l (resolutionStage hA hH l j)) fun j =>
    (congrArg (· ≫ _) (Functor.ofOpSequence_map_homOfLE_succ _ j)).trans <|
      (Category.assoc _ _ _).trans <|
        (congrArg (stageLift hA hH l j ≫ ·) (CellExtension.Factorization.incl_proj _)).trans
          (stageLift_app hA hH l j)

/-- The maps from `A`. -/
noncomputable def resolutionBase : (Functor.const ℕᵒᵖ).obj A ⟶ resolutionTower hA hH l :=
  Functor.whiskerLeft (resolutionIndex hA hH l) (koszulStage l).base ≫ resolutionIncl hA hH l

/-- The maps to the quotients are surjective in each degree. -/
theorem exists_resolutionProj_eq (j : ℕ) (i : ℤ)
    (c : ((koszulStage l).tower.obj (op (resolutionStage hA hH l j))).zeroHomology)
    (hc : c ∈ (ofAlgebra k _).obj.deg i) :
    ∃ p ∈ ((resolutionTower hA hH l).obj (op j)).obj.deg i,
      ((resolutionProj hA hH l).app (op j)).hom.toAlgHom p = c :=
  CellExtension.Factorization.exists_proj_eq
    ((koszulToHomology hA l).app (op (resolutionStage hA hH l j)))
    (fun _ hm _ hx => eq_zero_of_mem_degreeZeroDeg
      (A := ((koszulStage l).tower.obj (op (resolutionStage hA hH l j))).zeroHomology) hm.ne hx)
    i c hc

/-- The kernels of the maps to the quotients are acyclic. -/
theorem exists_primitive_resolutionProj (j : ℕ) (i : ℤ)
    (p : ((resolutionTower hA hH l).obj (op j)).obj.carrier)
    (hp : p ∈ ((resolutionTower hA hH l).obj (op j)).obj.deg i)
    (hp₀ : ((resolutionProj hA hH l).app (op j)).hom.toAlgHom p = 0)
    (hdp : ((resolutionTower hA hH l).obj (op j)).obj.d p = 0) :
    ∃ w ∈ ((resolutionTower hA hH l).obj (op j)).obj.deg (i + 1),
      ((resolutionProj hA hH l).app (op j)).hom.toAlgHom w = 0 ∧
        ((resolutionTower hA hH l).obj (op j)).obj.d w = p :=
  CellExtension.Factorization.exists_primitive
    ((koszulToHomology hA l).app (op (resolutionStage hA hH l j)))
    (fun m hm => koszulStage_eq_zero_of_neg hA l _ m hm) i p hp hp₀ hdp

variable {S : CommDGAlgCat.{u} k}

/-- The transition maps from the resolution after `j'` factor through the Koszul algebra. -/
theorem stageLift_incl_towerMap {j j' : ℕ} (h : j ≤ j') :
    stageLift hA hH l j' ≫ towerMap (koszulStage l).tower
        ((resolutionStage_strictMono hA hH l).monotone h) ≫
          (koszulExtension hA l (resolutionStage hA hH l j)).incl =
      towerMap (resolutionTower hA hH l) (h.trans j'.le_succ) := by
  have hn := (resolutionIncl hA hH l).naturality (homOfLE h).op
  refine (congrArg (stageLift hA hH l j' ≫ ·) hn).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine Eq.trans (congrArg (fun f : (resolutionTower hA hH l).obj (op (j' + 1)) ⟶
    (resolutionTower hA hH l).obj (op j') => f ≫ (resolutionTower hA hH l).map (homOfLE h).op) ?_)
    ((resolutionTower hA hH l).map_comp (homOfLE j'.le_succ).op (homOfLE h).op).symm
  exact (Functor.ofOpSequence_map_homOfLE_succ
    (X := fun j => (koszulExtension hA l (resolutionStage hA hH l j)).total)
    (fun j => stageLift hA hH l j ≫ (koszulExtension hA l _).incl) j').symm

/-- A map out of a Koszul algebra, restricted along the map from a later resolution, restricts on
`A` to itself. -/
theorem base_stageLift (i : ℕ) {n : ℕ} (hn : n ≤ resolutionStage hA hH l i) {T : CommDGAlgCat.{u} k}
    (u : (koszulStage l).tower.obj (op n) ⟶ T) :
    (resolutionBase hA hH l).app (op (i + 1)) ≫
        stageLift hA hH l i ≫ towerMap (koszulStage l).tower hn ≫ u =
      (koszulStage l).base.app (op n) ≫ u :=
  (Category.assoc _ _ _).trans <|
    (congrArg ((koszulStage l).base.app _ ≫ ·) (incl_stageLift_assoc hA hH l i _)).trans <|
      (TowerUnder.base_towerMap_assoc _ _ _).trans (TowerUnder.base_towerMap_assoc _ _ _)

/-- A map out of `A` at a vertex where the cycles are nilpotent extends to a late resolution. -/
theorem exists_vertex_fill_resolutionTower (t : A ⟶ (tensorForms S).obj (op ⦋0⦌))
    (hnil : ∀ f ∈ l, IsNilpotentAt t (𝟙 _) f) (j : ℕ) :
    ∃ j', j ≤ j' ∧ ∃ u : (resolutionTower hA hH l).obj (op j') ⟶ (tensorForms S).obj (op ⦋0⦌),
      (resolutionBase hA hH l).app (op j') ≫ u = t := by
  obtain ⟨n, -, u, hu⟩ := exists_vertex_fill_koszulStage t hnil 0
  let i := max j n
  have hn : n ≤ resolutionStage hA hH l i :=
    (le_max_right j n).trans (resolutionStage_strictMono hA hH l).le_apply
  refine ⟨i + 1, (le_max_left j n).trans i.le_succ,
    stageLift hA hH l i ≫ towerMap (koszulStage l).tower hn ≫ u, ?_⟩
  exact (base_stageLift hA hH l i hn u).trans hu

/-- **Spheres of maps out of the resolutions fill after passing to a later one**, over a filler
out of `A` at a vertex of which the cycles are nilpotent. -/
theorem exists_fill_resolutionTower {p j : ℕ}
    (s : Fin (p + 2) → ((resolutionTower hA hH l).obj (op j) ⟶ (tensorForms S).obj (op ⦋p⦌)))
    (hs : IsMapSphere s) (t : A ⟶ (tensorForms S).obj (op ⦋p + 1⦌))
    (hst : ∀ i, (resolutionBase hA hH l).app (op j) ≫ s i =
      t ≫ (tensorForms S).map (SimplexCategory.δ i).op)
    (θ : op ⦋p + 1⦌ ⟶ op ⦋0⦌) (hnil : ∀ f ∈ l, IsNilpotentAt t θ f) :
    ∃ j', ∃ h : j ≤ j',
      ∃ u : (resolutionTower hA hH l).obj (op j') ⟶ (tensorForms S).obj (op ⦋p + 1⦌),
        (resolutionBase hA hH l).app (op j') ≫ u = t ∧
          ∀ i, u ≫ (tensorForms S).map (SimplexCategory.δ i).op =
            towerMap (resolutionTower hA hH l) h ≫ s i := by
  let s₀ : Fin (p + 2) → ((koszulExtension hA l (resolutionStage hA hH l j)).total ⟶
      (tensorForms S).obj (op ⦋p⦌)) := s
  obtain ⟨n, h₀, u, hu, hus⟩ := exists_fill_koszulStage
    (fun i => (koszulExtension hA l (resolutionStage hA hH l j)).incl ≫ s₀ i) (hs.comp _) t
    (fun i => (Category.assoc _ _ _).symm.trans (hst i)) θ hnil
  let i := max j n
  have hn : n ≤ resolutionStage hA hH l i :=
    (le_max_right j n).trans (resolutionStage_strictMono hA hH l).le_apply
  refine ⟨i + 1, (le_max_left j n).trans i.le_succ,
    stageLift hA hH l i ≫ towerMap (koszulStage l).tower hn ≫ u, ?_, fun q => ?_⟩
  · exact (base_stageLift hA hH l i hn u).trans hu
  · rw [← stageLift_incl_towerMap hA hH l (le_max_left j n)]
    refine (Category.assoc _ _ _).trans ((congrArg (stageLift hA hH l i ≫ ·) ?_).trans
      (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).trans <| (congrArg (towerMap _ hn ≫ ·) (hus q)).trans <|
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _)
        ((koszulStage l).tower.map_comp (homOfLE hn).op (homOfLE h₀).op).symm).trans
          (Category.assoc _ _ _).symm

end CommDGAlgCat
