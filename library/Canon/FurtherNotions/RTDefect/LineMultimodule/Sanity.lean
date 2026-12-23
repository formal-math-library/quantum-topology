import Canon.Lemmas.FurtherTheory.RTDefect.CubicPair
import Canon.Lemmas.FurtherTheory.RTDefect.Multimodule
import Canon.Lemmas.FurtherTheory.RTDefect.OrientedWalls
import Canon.Lemmas.FurtherTheory.RTDefect.RegionLine
import Canon.Lemmas.FurtherTheory.RTDefect.RegionRibbon
import Canon.Lemmas.FurtherNotions.RTDefect.CarriedActions
import Canon.Lemmas.FurtherNotions.RTDefect.FurtherRegions
import Canon.Lemmas.FurtherNotions.RTDefect.LineMultimodule
import Canon.Lemmas.FurtherNotions.RTDefect.RegularPair
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Canon.FurtherNotions.RTDefect.LineMultimodule

/-!
# Tests for the multimodules of lines among more regions

Multimodules are modules over the tensor product of the algebras (`isAction_tensorAlgebra_iff`), and
bimodules if one of two algebras is negative (`isLineMultimodule_sideActions_iff`).  The cyclic ones
are multimodules (`isLineMultimodule_cyclic`).

The algebras of the walls act by commuting actions (`act_mul`, `act_comm`), for instance the algebra
of a wall on itself from both sides (`exists_iso_wallLine`).  Without further regions this is the
multimodule that labels the line (`exists_iso_label`), and inside one region it comes from the
category of this region (`exists_multimodule_of_region`).  The choice of the functor to the product
of the regions does not matter (`exists_iso_functor`).
-/

noncomputable section

universe v u w t

namespace FurtherNotions.RTDefect

open CategoryTheory MonoidalCategory TensorCat MonObj DefectTQFT.RTDefect FurtherTheory.RTDefect

section Actions

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] {M : B}

/-- The algebra `A` or, for a negative sign, its opposite. -/
def signedMon (A : Mon B) (s : ℤˣ) : Mon B where
  X := A.X
  mon := if s = 1 then A.mon else (Mon.braidedOpposite A).mon

private theorem isSignedAction_iff {A : Mon B} {s : ℤˣ} {a : A.X ⊗ M ⟶ M} :
    IsSignedAction A s a ↔ IsAction (signedMon A s) a := by
  have h₀ : (1 : ℤˣ) ≠ -1 := by decide
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun h' => absurd h' h₀⟩⟩
  · exact ⟨fun h => h.2 rfl, fun h => ⟨fun h' => absurd h' h₀.symm, fun _ => h⟩⟩

/-- **The commuting actions are the actions of the tensor product** of the algebras with their signs,
in its order. -/
theorem isAction_tensorAlgebra_iff {n : ℕ} (A : Fin n → Mon B) (s : Fin n → ℤˣ)
    (m : (tensorAlgebra fun i => signedMon (A i) (s i)).X ⊗ M ⟶ M) :
    IsAction (tensorAlgebra fun i => signedMon (A i) (s i)) m ↔
      ∃ a : ∀ i, (A i).X ⊗ M ⟶ M, IsLineMultimodule A s a ∧
        jointAction (fun i => signedMon (A i) (s i)) a = m := by
  refine ⟨fun h => ⟨fun i => (factorHom (fun i => signedMon (A i) (s i)) i).hom ▷ M ≫ m,
    ⟨fun i => isSignedAction_iff.2 (h.restrict _), h.comm_factorHom _⟩,
      (h.eq_jointAction _).symm⟩, ?_⟩
  rintro ⟨a, h, rfl⟩
  exact isAction_jointAction _ (fun i => isSignedAction_iff.1 (h.1 i)) h.2

variable {A D : Mon B}

/-- A left action of `A` and a right action of `D`, as actions from the left. -/
def sideActions (l : A.X ⊗ M ⟶ M) (r : M ⊗ D.X ⟶ M) : ∀ i : Fin 2, (![A, D] i).X ⊗ M ⟶ M
  | 0 => l
  | 1 => (β_ D.X M).hom ≫ r

/-- With a positive and a negative algebra the multimodules are **bimodules**. -/
theorem isLineMultimodule_sideActions_iff (l : A.X ⊗ M ⟶ M) (r : M ⊗ D.X ⟶ M) :
    IsLineMultimodule ![A, D] ![1, -1] (sideActions l r) ↔
      IsAction A l ∧ IsRightAction D r ∧ l ▷ D.X ≫ r = (α_ A.X M D.X).hom ≫ A.X ◁ r ≫ l := by
  have h₀ : (1 : ℤˣ) ≠ -1 := by decide
  rw [← isAction_braidedOpposite_iff, ← braidCommute_iff]
  refine ⟨fun h => ⟨(h.1 0).1 rfl, (h.1 1).2 rfl, h.2 0 1 (by decide)⟩, ?_⟩
  rintro ⟨h₁, h₂, h₃⟩
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    exacts [⟨fun _ => h₁, fun h => absurd h h₀⟩, ⟨fun h => absurd h h₀.symm, fun _ => h₂⟩]
  · fin_cases i <;> fin_cases j
    exacts [absurd hij (by decide), h₃, absurd hij (by decide), absurd hij (by decide)]

/-- An algebra is a multimodule over itself, from both sides. -/
theorem isLineMultimodule_regular (A : Mon B) :
    IsLineMultimodule ![A, A] ![1, -1] (sideActions μ[A.X] μ[A.X]) :=
  (isLineMultimodule_sideActions_iff _ _).2 ⟨⟨MonObj.one_mul _, MonObj.mul_assoc _⟩,
    ⟨MonObj.mul_one _, by simp⟩, MonObj.mul_assoc _⟩

/-- It is one over two copies of itself from the same side only if it is commutative. -/
theorem isLineMultimodule_twice_iff (A : Mon B) :
    IsLineMultimodule (fun _ : Fin 2 => A) (fun _ => 1) (fun _ => μ[A.X]) ↔
      (β_ A.X A.X).hom ≫ μ[A.X] = μ[A.X] := by
  have h₀ : (1 : ℤˣ) ≠ -1 := by decide
  have key : BraidCommute μ[A.X] μ[A.X] ↔
      ((β_ A.X A.X).hom ≫ μ[A.X]) ▷ A.X ≫ μ[A.X] = μ[A.X] ▷ A.X ≫ μ[A.X] := by
    rw [BraidCommute, ← MonObj.mul_assoc, ← comp_whiskerRight_assoc, Iso.eq_inv_comp,
      ← MonObj.mul_assoc, eq_comm]
  refine ⟨fun h => ?_, fun h => ⟨fun _ => ⟨fun _ => ⟨MonObj.one_mul _, MonObj.mul_assoc _⟩,
    fun h => absurd h h₀⟩, fun _ _ _ => key.2 (by rw [h])⟩⟩
  have h₁ := congrArg ((A.X ⊗ A.X) ◁ η[A.X] ≫ ·) (key.1 (h.2 0 1 (by decide)))
  rwa [whisker_exchange_assoc, whisker_exchange_assoc, MonObj.mul_one, rightUnitor_naturality,
    rightUnitor_naturality, cancel_epi] at h₁

end Actions

section Cyclic

variable {k : Type u} [CommRing k] {B : LinearRibbonCat.{v, w} k} {L : Type t}
  {alg : L → Mon B.Obj} {n : ℕ} {list : Fin n → L × ℤˣ}

/-- The actions of a **cyclic multimodule** are a multimodule over its signed algebras. -/
theorem isLineMultimodule_cyclic (N : CyclicMultimodule B alg list) :
    IsLineMultimodule (fun i => signedAlgebra B alg (list i)) (fun _ => 1) fun i =>
      (N.act i rfl).smul :=
  ⟨fun i => ⟨fun _ => ⟨(N.act i rfl).one_smul, (N.act i rfl).mul_smul⟩,
    fun h => absurd h (show (1 : ℤˣ) ≠ -1 by decide)⟩, N.act_comm⟩

/-- If no rotation leaves the list as it is, every multimodule is cyclic. -/
theorem exists_cyclicMultimodule (hn : n ≠ 0) (hl : CyclicMultimodule.IsAsymmetric list) {M : B.Obj}
    {a : ∀ i, (signedAlgebra B alg (list i)).X ⊗ M ⟶ M}
    (h : IsLineMultimodule (fun i => signedAlgebra B alg (list i)) (fun _ => 1) a) :
    ∃ (N : CyclicMultimodule B alg list) (e : N.obj ≅ M),
      ∀ i, (N.act i rfl).smul ≫ e.hom = _ ◁ e.hom ≫ a i :=
  ⟨.ofActions hn hl M (fun i _ h' => h' ▸ ⟨a i, ((h.1 i).1 rfl).1, ((h.1 i).1 rfl).2⟩) h.2, .refl M,
    fun i => (Category.comp_id (a i)).trans
      ((congrArg (· ≫ a i) (whiskerLeft_id _ M)).trans (Category.id_comp _)).symm⟩

end Cyclic

section General

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  (x : LineLabel P E) {R : Finset ι} (hR : loopRegions x.region ⊆ R)

/-- The algebra of a wall of a line, in the product of the regions `R`. -/
abbrev wallAlgebra (i : Fin x.size) : Mon (regionProduct E R).carrier :=
  (wallFunctor P E R (hR (x.wall i).2.1) (hR (x.wall i).2.2)).mapMon.obj
    ⟨(x.wall i).1.surface.obj⟩

/-- The walls act on the object of a line, positive ones through their algebras and negative ones
through the opposite algebras. -/
theorem act_mul (i : Fin x.size) :
    let A := (wallAlgebra x hR i).X
    let M := (lineMultimodule x hR).1.1
    let l : A ⊗ M ⟶ M := (lineMultimodule x hR).1.2 i
    η[A] ▷ M ≫ l = (λ_ M).hom ∧ (x.sign i = 1 → μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) ∧
      (x.sign i = -1 → ((β_ A A).hom ≫ μ[A]) ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) := by
  have h := (lineMultimodule x hR).2.1 i
  refine ⟨?_, fun hs => (h.1 hs).2, fun hs => (h.2 hs).2⟩
  rcases Int.units_eq_one_or (x.sign i) with hs | hs
  exacts [(h.1 hs).1, (h.2 hs).1]

/-- The actions of two walls commute with respect to the braiding. -/
theorem act_comm {i j : Fin x.size} (h : i < j) :
    let A := (wallAlgebra x hR i).X
    let D := (wallAlgebra x hR j).X
    let M := (lineMultimodule x hR).1.1
    let a : A ⊗ M ⟶ M := (lineMultimodule x hR).1.2 i
    let d : D ⊗ M ⟶ M := (lineMultimodule x hR).1.2 j
    D ◁ a ≫ d = (α_ D A M).inv ≫ (β_ D A).hom ▷ M ≫ (α_ A D M).hom ≫ A ◁ d ≫ a :=
  (lineMultimodule x hR).2.2 i j h

/-- Without further regions this is the multimodule that labels the line. -/
theorem exists_iso_label : ∃ e : (lineMultimodule x subset_rfl).1.1 ≅ x.obj,
    ∀ i, (lineMultimodule x subset_rfl).1.2 i ≫ e.hom = _ ◁ e.hom ≫ x.act i :=
  exists_iso_lineMultimodule_self x

/-- **The functor does not matter.**  Every braided functor that respects the regions carries the
label to this multimodule, when the algebras of the walls are compared on the objects `X ⊠ Y`. -/
theorem exists_iso_functor
    (F : (regionProduct E (loopRegions x.region)).carrier ⥤ (regionProduct E R).carrier) [F.Braided]
    [F.Additive] [F.Linear k]
    (σ : ∀ i (h : i ∈ loopRegions x.region), regionFunctor E _ h ⋙ F ≅ regionFunctor E R (hR h))
    (hσ : ∀ i h, NatTrans.IsMonoidal (σ i h).hom) :
    ∃ e : (lineMultimodule x hR).1.1 ≅ F.obj x.obj, ∀ (i : Fin x.size)
      (ω : wallFunctor P E _ (x.wall i).2.1 (x.wall i).2.2 ⋙ F ≅ wallFunctor P E R _ _),
      (∀ X Y, F.map ((wallFunctorIso P E _ (x.wall i).2.1 (x.wall i).2.2).inv.app (X, Y)) ≫
          ω.hom.app ((P _ _).pairing.obj (X, Y)) =
        Functor.OplaxMonoidal.δ F _ _ ≫
          ((σ _ (x.wall i).2.1).hom.app X ⊗ₘ (σ _ (x.wall i).2.2).hom.app Y) ≫
          (wallFunctorIso P E R (hR (x.wall i).2.1) (hR (x.wall i).2.2)).inv.app (X, Y)) →
        (lineMultimodule x hR).1.2 i ≫ e.hom = _ ◁ e.hom ≫ ω.inv.app _ ▷ _ ≫
          Functor.LaxMonoidal.μ F _ _ ≫ F.map (x.act i) :=
  exists_iso_lineMultimodule x hR F σ hσ

/-- The comparison of the algebras of the walls, on the objects `X ⊠ Y`. -/
private theorem wallInclusionIso_pair {S R : Finset ι} (hR : S ⊆ R) {i j : ι} (hi : i ∈ S)
    (hj : j ∈ S) (X : C i) (Y : C j) :
    (regionInclusion E hR).map ((wallFunctorIso P E S hi hj).inv.app (X, Y)) ≫
        (wallInclusionIso P E hR hi hj).hom.app ((P i j).pairing.obj (X, Y)) =
      Functor.OplaxMonoidal.δ (regionInclusion E hR) _ _ ≫
        ((regionInclusionIso E hR i hi).hom.app X ⊗ₘ (regionInclusionIso E hR j hj).hom.app Y) ≫
          (wallFunctorIso P E R (hR hi) (hR hj)).inv.app (X, Y) :=
  (eq_wallInclusionIso_iff P E hR hi hj _).1 rfl X Y

/-- The regions may be added in two steps. -/
theorem exists_iso_trans {R' : Finset ι} (h : R ⊆ R') :
    let F := regionInclusion E h
    ∃ e : (lineMultimodule x (hR.trans h)).1.1 ≅ F.obj (lineMultimodule x hR).1.1,
      ∀ i, (lineMultimodule x (hR.trans h)).1.2 i ≫ e.hom =
        _ ◁ e.hom ≫ (wallInclusionIso P E h _ _).inv.app _ ▷ _ ≫
          Functor.LaxMonoidal.μ F _ _ ≫ F.map ((lineMultimodule x hR).1.2 i) := by
  intro F
  let S := loopRegions x.region
  let σ (i) (hi : i ∈ S) : regionFunctor E S hi ⋙ regionInclusion E hR ⋙ F ≅
      regionFunctor E R' (h (hR hi)) :=
    (Functor.associator _ _ _).symm ≪≫
      (Functor.isoWhiskerRight (regionInclusionIso E hR i hi) F :) ≪≫
        regionInclusionIso E h i (hR hi)
  have hσ (i hi) : NatTrans.IsMonoidal (σ i hi).hom := by
    have := isMonoidal_regionInclusionIso E hR i hi
    have := isMonoidal_regionInclusionIso E h i (hR hi)
    exact inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (regionInclusionIso E hR i hi).hom F ≫
        (regionInclusionIso E h i (hR hi)).hom))
  obtain ⟨e, he⟩ := exists_iso_lineMultimodule x (hR.trans h) (regionInclusion E hR ⋙ F) σ hσ
  refine ⟨e, fun i => ?_⟩
  obtain ⟨hi, hj⟩ := (x.wall i).2
  let ω : wallFunctor P E S hi hj ⋙ regionInclusion E hR ⋙ F ≅
      wallFunctor P E R' (h (hR hi)) (h (hR hj)) :=
    (Functor.associator _ _ _).symm ≪≫
      (Functor.isoWhiskerRight (wallInclusionIso P E hR hi hj) F :) ≪≫
        wallInclusionIso P E h (hR hi) (hR hj)
  refine (he i ω fun X Y => ?_).trans (congrArg (_ ≫ ·) ?_)
  · have h₁ (X) : ω.hom.app X = F.map ((wallInclusionIso P E hR _ _).hom.app X) ≫
      (wallInclusionIso P E h _ _).hom.app X := Category.id_comp _
    have h₂ {i} (hi : i ∈ S) (X) : (σ i hi).hom.app X =
      F.map ((regionInclusionIso E hR i hi).hom.app X) ≫
        (regionInclusionIso E h i (hR hi)).hom.app X := Category.id_comp _
    rw [h₁, h₂, h₂, Functor.OplaxMonoidal.comp_δ, Functor.comp_map, ← Functor.map_comp_assoc,
      wallInclusionIso_pair hR hi hj]
    simp only [Functor.map_comp, Category.assoc]
    rw [wallInclusionIso_pair h (hR hi) (hR hj), ← tensorHom_comp_tensorHom_assoc,
      Functor.OplaxMonoidal.δ_natural_assoc]
  · have h₃ (X) : ω.inv.app X = (wallInclusionIso P E h _ _).inv.app X ≫
      F.map ((wallInclusionIso P E hR _ _).inv.app X) := Category.comp_id _
    rw [h₃]
    exact whiskerRight_comp_imageAct (regionInclusion E hR) F (x.act i) _ _

/-- The objects of regions away from the line do not notice it. -/
theorem centralize_away {r : ι} (hr : r ∈ R) (h : r ∉ loopRegions x.region) (Y : C r) :
    Centralize ((regionFunctor E R hr).obj Y) (lineMultimodule x hR).1.1 :=
  centralize_regionInclusion hR hr h Y x.obj

/-- An object of `C ⊠ D^rev` for two regions `C` and `D` at the line that gives its object does so
among more regions. -/
theorem nonempty_iso_wall {i j : ι} (hi : i ∈ loopRegions x.region) (hj : j ∈ loopRegions x.region)
    {X : (P i j).carrier} (e : (wallFunctor P E _ hi hj).obj X ≅ x.obj) :
    Nonempty ((wallFunctor P E R (hR hi) (hR hj)).obj X ≅ (lineMultimodule x hR).1.1) :=
  ⟨(wallInclusionIso P E hR hi hj).symm.app X ≪≫ (regionInclusion E hR).mapIso e⟩

/-- **Inside one region** the multimodule comes from the category of this region: from an object
with actions of algebras that give those of the walls. -/
theorem exists_multimodule_of_region [∀ i, Limits.HasFiniteBiproducts (C i)] {r : ι} (hr : r ∈ R)
    (h : ∀ a, x.region a = r) :
    let F := regionFunctor E R hr
    ∃ (X : C r) (A : Fin x.size → Mon (C r)) (a : ∀ i, (A i).X ⊗ X ⟶ X)
      (e : F.obj X ≅ (lineMultimodule x hR).1.1)
      (α : ∀ i, F.mapMon.obj (A i) ≅ wallAlgebra x hR i),
      ∀ i, Functor.LaxMonoidal.μ F _ _ ≫ F.map (a i) ≫ e.hom =
        ((α i).hom.hom ⊗ₘ e.hom) ≫ (lineMultimodule x hR).1.2 i := by
  intro F
  have hS : loopRegions x.region = {r} := by
    ext i
    simp [h, eq_comm]
  have hm : r ∈ loopRegions x.region := hS ▸ Finset.mem_singleton_self r
  let G := regionFunctor E (loopRegions x.region) hm
  have hb := bijective_regionFunctor_map (E := E) hS hm
  have : G.Full := ⟨fun f => (hb _ _).2 f⟩
  have : G.Faithful := ⟨fun h => (hb _ _).1 h⟩
  obtain ⟨X, ⟨e⟩⟩ := exists_regionFunctor_iso (E := E) hS hm x.obj
  have hA (i : Fin x.size) := (Functor.essImage_mapMon (F := G)
    (M := (wallFunctor P E _ (x.wall i).2.1 (x.wall i).2.2).mapMon.obj
      ⟨(x.wall i).1.surface.obj⟩)).2 (exists_regionFunctor_iso (E := E) hS hm _)
  choose A hA using hA
  let β (i) := (hA i).some
  let I := regionInclusion E hR
  let σ : G ⋙ I ≅ F := regionInclusionIso E hR r hm
  have hσ : NatTrans.IsMonoidal σ.hom := isMonoidal_regionInclusionIso E hR r hm
  have hω (i : Fin x.size) := isMonoidal_wallInclusionIso P E hR (x.wall i).2.1 (x.wall i).2.2
  let α (i) : F.mapMon.obj (A i) ≅ wallAlgebra x hR i :=
    (Functor.mapMonNatIso σ).symm.app (A i) ≪≫ Functor.mapMonCompIso.app (A i) ≪≫
      I.mapMon.mapIso (β i) ≪≫ Functor.mapMonCompIso.symm.app _ ≪≫
        (Functor.mapMonNatIso (wallInclusionIso P E hR (x.wall i).2.1 (x.wall i).2.2)).app _
  choose a ha using fun i => exists_map_action G e (((β i).hom.hom ⊗ₘ e.hom) ≫ x.act i)
  refine ⟨X, A, a, σ.symm.app X ≪≫ I.mapIso e, α, fun i => ?_⟩
  refine (map_action_comp σ (ha i) ((wallInclusionIso P E hR _ _).app _)).trans
    (congrArg (fun f => (f ⊗ₘ _) ≫ _) ?_)
  exact (congrArg (_ ≫ ·) ((Category.id_comp _).trans
    (congrArg (_ ≫ ·) (Category.id_comp _)))).symm

/-- The algebra of a wall on itself is that of the wall among more regions on itself. -/
theorem exists_iso_regular {r : ι} (hR : insideRegions r 1 ⊆ R)
    (h : IsRibbon (regionProduct E (insideRegions r 1)).twist)
    (w : WallAmong P (insideRegions r 1)) :
    let x : LineLabel P E := regionLine h ![(w, 1)] (.regular _)
    let A := (wallAlgebra x hR (0 : Fin 1)).X
    ∃ e : (lineMultimodule x hR).1.1 ≅ A,
      (lineMultimodule x hR).1.2 (0 : Fin 1) ≫ e.hom = A ◁ e.hom ≫ μ[A] := by
  intro x A
  let A₀ : Mon (P _ _).carrier := ⟨w.1.surface.obj⟩
  let ω := wallInclusionIso P E hR w.2.1 w.2.2
  have hω : NatTrans.IsMonoidal ω.hom := isMonoidal_wallInclusionIso P E hR w.2.1 w.2.2
  let f : (regionInclusion E hR).mapMon.obj ((wallFunctor P E _ w.2.1 w.2.2).mapMon.obj A₀) ≅
      (wallFunctor P E R (hR w.2.1) (hR w.2.2)).mapMon.obj A₀ :=
    Functor.mapMonCompIso.symm.app A₀ ≪≫ (Functor.mapMonNatIso ω).app A₀
  have h₁ : x.act (0 : Fin 1) = μ[((wallFunctor P E _ w.2.1 w.2.2).mapMon.obj A₀).X] :=
    Category.id_comp _
  have h₂ : f.inv.hom = ω.inv.app _ := Category.comp_id _
  refine ⟨(Mon.forget _).mapIso f, (congrArg (· ≫ _) ?_).trans (inv_whiskerRight_mul_comp f)⟩
  exact (congrArg (fun a => ω.inv.app _ ▷ _ ≫ Functor.LaxMonoidal.μ (regionInclusion E hR) _ _ ≫
    (regionInclusion E hR).map a) h₁).trans (congrArg (fun g => g ▷ _ ≫ _) h₂.symm)

/-- The regions around a curve in a wall. -/
abbrev besideWall (w : WallLabel P) : Fin 3 → ι :=
  ![w.source, w.target, w.source]

/-- A curve in a wall as a line at which the wall is met twice, with its algebra as a bimodule over
itself. -/
def wallLine (w : WallLabel P) (h : IsRibbon (regionProduct E (loopRegions (besideWall w))).twist) :
    LineLabel P E :=
  let w' : WallAmong P (loopRegions (besideWall w)) := ⟨w, mem_loopRegions _ 0, mem_loopRegions _ 1⟩
  { size := 2
    region := besideWall w
    region_last := rfl
    wall i := (![(w', 1), (w', -1)] i).1
    sign i := (![(w', 1), (w', -1)] i).2
    source_wall i := by fin_cases i <;> rfl
    target_wall i := by fin_cases i <;> rfl
    isRibbon := h
    multimodule := regularPair w' }

/-- Its multimodule among more regions is the algebra of the wall there, which acts on itself from
both sides. -/
theorem exists_iso_wallLine (w : WallLabel P) (hR : loopRegions (besideWall w) ⊆ R)
    (h : IsRibbon (regionProduct E (loopRegions (besideWall w))).twist) :
    let x : LineLabel P E := wallLine w h
    let A := (wallAlgebra x hR (0 : Fin 2)).X
    ∃ e : (lineMultimodule x hR).1.1 ≅ A,
      (lineMultimodule x hR).1.2 (0 : Fin 2) ≫ e.hom = A ◁ e.hom ≫ μ[A] ∧
        (lineMultimodule x hR).1.2 (1 : Fin 2) ≫ e.hom = A ◁ e.hom ≫ (β_ A A).hom ≫ μ[A] := by
  intro x A
  let A₀ : Mon (P _ _).carrier := ⟨w.surface.obj⟩
  let I := regionInclusion E hR
  have hi : w.source ∈ loopRegions (besideWall w) := mem_loopRegions (besideWall w) 0
  have hj : w.target ∈ loopRegions (besideWall w) := mem_loopRegions (besideWall w) 1
  let ω := wallInclusionIso P E hR hi hj
  have hω : NatTrans.IsMonoidal ω.hom := isMonoidal_wallInclusionIso P E hR hi hj
  let A' := (wallFunctor P E _ hi hj).mapMon.obj A₀
  let f : I.mapMon.obj A' ≅ (wallFunctor P E R (hR hi) (hR hj)).mapMon.obj A₀ :=
    Functor.mapMonCompIso.symm.app A₀ ≪≫ (Functor.mapMonNatIso ω).app A₀
  have h₁ : x.act (0 : Fin 2) = μ[A'.X] := Category.id_comp _
  have h₂ : x.act (1 : Fin 2) = (β_ A'.X A'.X).hom ≫ μ[A'.X] := Category.id_comp _
  have h₃ : f.inv.hom = ω.inv.app _ := Category.comp_id _
  refine ⟨(Mon.forget _).mapIso f, (congrArg (· ≫ _) ?_).trans (inv_whiskerRight_mul_comp f), ?_⟩
  · exact (congrArg (fun a => ω.inv.app _ ▷ _ ≫ Functor.LaxMonoidal.μ I _ _ ≫ I.map a) h₁).trans
      (congrArg (fun g => g ▷ _ ≫ _) h₃.symm)
  · have h₄ : Functor.LaxMonoidal.μ I _ _ ≫ I.map ((β_ A'.X A'.X).hom ≫ μ[A'.X]) =
        (β_ _ _).hom ≫ μ[(I.mapMon.obj A').X] := by
      rw [Functor.map_comp, Functor.LaxBraided.braided_assoc]
      rfl
    refine (congrArg (· ≫ _) ((congrArg (fun a => ω.inv.app _ ▷ _ ≫ Functor.LaxMonoidal.μ I _ _ ≫
      I.map a) h₂).trans ((congrArg (_ ≫ ·) h₄).trans ?_))).trans
        (inv_whiskerRight_braiding_mul_comp f)
    exact congrArg (fun g => g ▷ _ ≫ _) h₃.symm

variable (P E) in
/-- The object `X ⊠ 𝟙` at a wall is that of `X`. -/
private theorem nonempty_iso_pair {i j : ι} (hi : i ∈ R) (hj : j ∈ R) (X : C i) :
    Nonempty ((wallFunctor P E R hi hj).obj ((P i j).pairing.obj (X, 𝟙_ (C j))) ≅
      (regionFunctor E R hi).obj X) :=
  ⟨(wallFunctorIso P E R hi hj).app (X, 𝟙_ (C j)) ≪≫
    whiskerLeftIso _ (Functor.Monoidal.εIso (regionFunctor E R hj)).symm ≪≫ ρ_ _⟩

end General

section Cubic

open DefectTQFT.RTDefect.GradedAlgebra

attribute [local instance] DefectTQFT.RTDefect.GradedAlgebra.frobenius
  DefectTQFT.RTDefect.GradedAlgebra.homDecEq

/-- The cubic group algebra is no multimodule over two copies of itself from the same side. -/
theorem not_isLineMultimodule_cubic :
    ¬ IsLineMultimodule (fun _ : Fin 2 => (⟨all⟩ : Mon Graded)) (fun _ => 1) fun _ => μ[all] :=
  fun h => absurd ((isLineMultimodule_twice_iff _).1 h) (by decide)

/-- The lines among the cubic and the trivial region. -/
abbrev CubicLine : Type 1 :=
  LineLabel (C := CubicPair.Category) CubicPair.folded fun {n} f => CubicPair.regions (n := n) f

/-- The functor of the cubic region. -/
abbrev cubicFunctor {R : Finset (ULift.{1} Bool)} (hr : (⟨true⟩ : ULift.{1} Bool) ∈ R) :
    CubicPair.Category ⟨true⟩ ⥤ (regionProduct (k := ZMod 7) (C := CubicPair.Category)
      (θ := CubicPair.twist) (fun {n} f => CubicPair.regions (n := n) f) R).carrier :=
  regionFunctor (k := ZMod 7) (i := ⟨true⟩) (θ := CubicPair.twist)
    (fun {n} f => CubicPair.regions (n := n) f) R hr

variable {R : Finset (ULift.{1} Bool)}

/-- **The group algebra of the cubic region on itself** is the multimodule of a line, also among
both regions. -/
theorem exists_cubic_line (hr : ⟨true⟩ ∈ R) :
    ∃ (x : CubicLine) (hR : loopRegions x.region ⊆ R) (i : Fin x.size),
      let A := (wallAlgebra x hR i).X
      Nonempty (A ≅ (cubicFunctor hr).obj all) ∧ ∃ e : (lineMultimodule x hR).1.1 ≅ A,
        (lineMultimodule x hR).1.2 i ≫ e.hom = A ◁ e.hom ≫ μ[A] := by
  have hS : insideRegions (⟨true⟩ : ULift.{1} Bool) 1 ⊆ R :=
    (insideRegions_eq _ _).trans_subset (Finset.singleton_subset_iff.2 hr)
  let w : WallAmong (C := CubicPair.Category) CubicPair.folded (insideRegions ⟨true⟩ 1) :=
    ⟨⟨⟨true⟩, ⟨true⟩, surfaceLeft (C := CubicPair.Category) CubicPair.folded (i := ⟨true⟩)
      (j := ⟨true⟩) (VecG.isRibbon_twist _) (VecG.isRibbon_twist _) all
        ((DefectTQFT.isDeltaSeparableSymmetric_iff (VecG.isRibbon_twist _) _).2
          ⟨comul_mul, pairing_symm⟩)⟩, mem_insideRegions _ _, mem_insideRegions _ _⟩
  have h : IsRibbon (regionProduct (k := ZMod 7) (C := CubicPair.Category) (θ := CubicPair.twist)
      (fun {n} f => CubicPair.regions (n := n) f) (insideRegions ⟨true⟩ 1)).twist :=
    isRibbon_regionProduct _ fun _ => VecG.isRibbon_twist _
  exact ⟨regionLine h ![(w, 1)] (.regular _), hS, (0 : Fin 1),
    nonempty_iso_pair CubicPair.folded (fun {n} f => CubicPair.regions (n := n) f) hr hr
      (all : CubicPair.Category ⟨true⟩), exists_iso_regular hS h w⟩

/-- The unit of a region is not zero. -/
private theorem id_unit_ne (i : ULift.{1} Bool) : 𝟙 (𝟙_ (CubicPair.Category i)) ≠ 0 := fun h =>
  one_ne_zero ((VecG.mat_id_apply_self _ _).symm.trans
    (congrArg (fun f => VecG.mat f PUnit.unit PUnit.unit) h))

/-- The cubic group algebra does not centralise itself. -/
private theorem not_centralize_all :
    ¬ Centralize (C := CubicPair.Category ⟨true⟩) all all := by
  intro h
  have := (VecG.centralize_iff (ζ := CubicPair.braidingCocycle true) all all).1 h (1 : ZMod 3)
    (1 : ZMod 3)
  revert this
  decide

/-- It is the object of no line away from the cubic region. -/
theorem isEmpty_cubic_iso (x : CubicLine) (hR : loopRegions x.region ⊆ R) (hr : ⟨true⟩ ∈ R)
    (hx : ⟨true⟩ ∉ loopRegions x.region) :
    IsEmpty ((lineMultimodule x hR).1.1 ≅ (cubicFunctor hr).obj all) := by
  refine ⟨fun e => ?_⟩
  have : (cubicFunctor hr).Faithful := faithful_regionFunctor (k := ZMod 7)
    (C := CubicPair.Category) (θ := CubicPair.twist) id_unit_ne hr
  have h : Centralize ((cubicFunctor hr).obj all) ((cubicFunctor hr).obj all) :=
    (centralize_away x hR hr hx all).of_iso_right e
  have := Centralize.of_map (cubicFunctor hr) h
  exact not_centralize_all this

end Cubic

end FurtherNotions.RTDefect

end
