/-
Homotopy pullback squares along left fibrations with initial objects.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.CoreProducts
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibreSquares
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian.Absolute
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.PointedChains
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SquareFibres

/-!
# Squares along left fibrations with initial objects

Let four left fibrations with strongly initial objects, compatible with the maps of a square,
lie over a square of quasicategories.  If the cores of the maps out of every simplex into the
square downstairs form homotopy pullback squares, so do those upstairs: chains upstairs are
chains downstairs one longer from the image of the initial object.

## Main results

* `HigherCat.Bridge.isHomotopyPullback_coreMap_ihom_of_leftFibration`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

variable {X Y Z : SSet.{u}}

/-- The maps of chains compose. -/
theorem chainsPush_comp (f : X ⟶ Y) (g : Y ⟶ Z) {x : X _⦋0⦌} {y : Y _⦋0⦌} {z : Z _⦋0⦌}
    (hf : f.app _ x = y) (hg : g.app _ y = z) {h : X ⟶ Z} (hh : f ≫ g = h) (hx : h.app _ x = z)
    (j : ℕ) : chainsPush f hf j ≫ chainsPush g hg j = chainsPush h hx j := by
  refine (cancel_mono (chainsFrom z j).ι).1 ?_
  simp only [chainsPush, Category.assoc, Subcomplex.lift_ι, ← hh,
    CategoryTheory.Functor.map_comp, Subcomplex.lift_ι_assoc]

/-- The maps of chains are natural in forgetting the first vertex. -/
theorem chainsPush_tail (f : X ⟶ Y) {x : X _⦋0⦌} {y : Y _⦋0⦌} (hf : f.app _ x = y) (j : ℕ) :
    chainsPush f hf j ≫ chainsTail y j = chainsTail x j ≫ (ihom (Δ[j] : SSet.{u})).map f := by
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [chainsPush, Subcomplex.lift_ι]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((MonoidalClosed.pre (SSet.stdSimplex.δ 0)).naturality f)).trans (Category.assoc _ _ _).symm)

/-- In the point all simplices are in the core. -/
theorem isIso_core_ι_point : IsIso (SSet.core (Δ[0] : SSet.{u})).ι := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have hmem : ∀ {m : SimplexCategoryᵒᵖ} (x : (Δ[0] : SSet.{u}).obj m),
      x ∈ (SSet.core (Δ[0] : SSet.{u})).obj m := by
    rintro ⟨⟨m⟩⟩ x
    have h := (SSet.core (Δ[0] : SSet.{u})).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op
      (Canon.vertex_mem_core (SSet.stdSimplex.obj₀Equiv.symm 0))
    exact (SSet.stdSimplex.ext _ x fun _ => Subsingleton.elim (α := Fin 1) _ _ : _ = x) ▸ h
  let l : (Δ[0] : SSet.{u}) ⟶ (SSet.core (Δ[0] : SSet.{u}) : SSet.{u}) :=
    Subcomplex.lift (𝟙 _) (by rintro m x -; exact hmem x)
  have hl : l ≫ (SSet.core (Δ[0] : SSet.{u})).ι = 𝟙 _ := Subcomplex.lift_ι _ _
  exact ⟨l, (cancel_mono (SSet.core (Δ[0] : SSet.{u})).ι).1 ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hl).trans ((Category.comp_id _).trans (Category.id_comp _).symm))), hl⟩

/-- The point of the core of maps out of a point given by a vertex. -/
noncomputable def corePoint [Quasicategory X] (x : X _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ (SSet.core ((ihom (Δ[0] : SSet.{u})).obj X) : SSet.{u}) :=
  SSet.yonedaEquiv.symm ⟨vertexHom x, Canon.vertex_mem_core _⟩

/-- The point given by a vertex is constant at it. -/
theorem corePoint_ι [Quasicategory X] (x : X _⦋0⦌) :
    corePoint x ≫ (SSet.core _).ι = SSet.const (vertexHom x) := by
  apply SSet.yonedaEquiv.injective
  exact (SSet.yonedaEquiv_comp _ _).trans ((congrArg ((SSet.core _).ι.app _)
    (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans (SSet.yonedaEquiv_const _).symm)

/-- Maps carry the points of vertices to those of their images. -/
theorem corePoint_map [Quasicategory X] [Quasicategory Y] (f : X ⟶ Y) {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (hf : f.app _ x = y) :
    corePoint x ≫ SSet.coreMap ((ihom (Δ[0] : SSet.{u})).map f) = corePoint y := by
  refine (cancel_mono (SSet.core _).ι).1 ?_
  rw [Category.assoc, corePoint_ι]
  refine (congrArg (corePoint x ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_
  rw [← Category.assoc, corePoint_ι, SSet.const_comp, map_vertexHom, hf]

/-- The core of the chains from a vertex is a fibre of the cores. -/
theorem isPullback_coreMap_chainsFrom [Quasicategory X] (x : X _⦋0⦌) (j : ℕ) :
    IsPullback (SSet.coreMap (chainsFrom x j).ι)
      (SSet.stdSimplex.isTerminalObj₀.from (SSet.core (chainsFrom x j : SSet.{u}) : SSet.{u}))
      (SSet.coreMap (chainStart X (j + 1))) (corePoint x) := by
  have : Mono (firstVertex.{u} (j + 1)) := SSet.stdSimplex.isTerminalObj₀.mono_from _
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := fibration_coreMap_pre (X := X) (firstVertex.{u} (j + 1))
  have sq : IsPullback (SSet.stdSimplex.isTerminalObj₀.from (chainsFrom x j : SSet.{u}))
      (chainsFrom x j).ι (SSet.const (vertexHom x) : (Δ[0] : SSet.{u}) ⟶ _)
      (chainStart X (j + 1)) :=
    IsPullback.mk' (by rw [SSet.comp_const, fibre_ι_comp])
      (fun C u v _ e => (cancel_mono (chainsFrom x j).ι).1 e)
      (fun C u v e => ⟨Subcomplex.lift v (range_le_fibre _ _ _ (by rw [← e, SSet.comp_const])),
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Subcomplex.lift_ι _ _⟩)
  have : SSet.KanComplex (SSet.core (Δ[0] : SSet.{u}) : SSet.{u}) :=
    SSet.kanComplex_core_of_quasicategory _
  have := isIso_core_ι_point.{u}
  refine ((isPullback_coreMap_of_isPullback sq).flip).of_iso (Iso.refl _) (Iso.refl _)
    (asIso (SSet.core (Δ[0] : SSet.{u})).ι) (Iso.refl _) (by simp)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp) ?_
  rw [Iso.refl_hom, Category.comp_id, asIso_hom]
  refine (cancel_mono (SSet.core _).ι).1 ?_
  rw [Category.assoc, corePoint_ι, SSet.comp_const]
  exact (Subcomplex.lift_ι _ _).trans (SSet.comp_const _ _)

variable {EW EX EY EZ FW FX FY FZ : SSet.{u}} [Quasicategory EW] [Quasicategory EX]
  [Quasicategory EY] [Quasicategory EZ] [Quasicategory FW] [Quasicategory FX] [Quasicategory FY]
  [Quasicategory FZ]

/-- The trivial fibration of chains along a left fibration is a weak equivalence of cores, and
so is forgetting the first vertex. -/
theorem isWeakEquivalence_coreMap_chains {U : X ⟶ Y} [Quasicategory X]
    (hU : IsCoCartesianFibration U) (hall : ∀ e, IsCoCartesianEdge U e) {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (hx : IsStronglyInitial x) (hxy : U.app _ x = y) (j : ℕ) :
    Quasicategory (chainsFrom x j : SSet.{u}) ∧ Quasicategory (chainsFrom y j : SSet.{u}) ∧
      IsWeakEquivalence (SSet.coreMap (chainsPush U hxy j)) ∧
      IsWeakEquivalence (SSet.coreMap (chainsTail x j)) := by
  have h₁ := rlp_chainsTail hx j
  have h₂ := rlp_chainsPush hU hall hxy j
  have := SSet.quasicategory_of_rlp h₁
  have := SSet.quasicategory_of_rlp_source h₂
  exact ⟨inferInstance, inferInstance,
    isWeakEquivalence_coreMap_of_coreMap
      (isWeakEquivalence_coreMap_of_isCategoricalEquivalence
        (SSet.isCategoricalEquivalence_of_rlp h₂)),
    isWeakEquivalence_coreMap_of_coreMap
      (isWeakEquivalence_coreMap_of_isCategoricalEquivalence
        (SSet.isCategoricalEquivalence_of_rlp h₁))⟩

/-- Squares of maps out of simplices lift along left fibrations with compatible strongly initial
objects. -/
theorem isHomotopyPullback_coreMap_ihom_of_leftFibration {UW : EW ⟶ FW} {UX : EX ⟶ FX}
    {UY : EY ⟶ FY} {UZ : EZ ⟶ FZ}
    (hUW : IsCoCartesianFibration UW ∧ ∀ e, IsCoCartesianEdge UW e)
    (hUX : IsCoCartesianFibration UX ∧ ∀ e, IsCoCartesianEdge UX e)
    (hUY : IsCoCartesianFibration UY ∧ ∀ e, IsCoCartesianEdge UY e)
    (hUZ : IsCoCartesianFibration UZ ∧ ∀ e, IsCoCartesianEdge UZ e) {eW : EW _⦋0⦌} {eX : EX _⦋0⦌}
    {eY : EY _⦋0⦌} {eZ : EZ _⦋0⦌} (iW : IsStronglyInitial eW) (iX : IsStronglyInitial eX)
    (iY : IsStronglyInitial eY) (iZ : IsStronglyInitial eZ) {a : EW ⟶ EX} {b : EW ⟶ EY}
    {f : EX ⟶ EZ} {g : EY ⟶ EZ} {a₀ : FW ⟶ FX} {b₀ : FW ⟶ FY} {f₀ : FX ⟶ FZ} {g₀ : FY ⟶ FZ}
    (na : a ≫ UX = UW ≫ a₀) (nb : b ≫ UY = UW ≫ b₀) (nf : f ≫ UZ = UX ≫ f₀)
    (ng : g ≫ UZ = UY ≫ g₀) (w : a ≫ f = b ≫ g) (w₀ : a₀ ≫ f₀ = b₀ ≫ g₀)
    (ha : a.app _ eW = eX) (hb : b.app _ eW = eY) (hf : f.app _ eX = eZ) (hg : g.app _ eY = eZ)
    (h₀ : ∀ n : ℕ, IsHomotopyPullback (coreMap ((ihom (Δ[n] : SSet.{u})).map a₀))
      (coreMap ((ihom (Δ[n] : SSet.{u})).map b₀)) (coreMap ((ihom (Δ[n] : SSet.{u})).map f₀))
      (coreMap ((ihom (Δ[n] : SSet.{u})).map g₀))) (j : ℕ) :
    IsHomotopyPullback (coreMap ((ihom (Δ[j] : SSet.{u})).map a))
      (coreMap ((ihom (Δ[j] : SSet.{u})).map b)) (coreMap ((ihom (Δ[j] : SSet.{u})).map f))
      (coreMap ((ihom (Δ[j] : SSet.{u})).map g)) := by
  have hz : ∀ {A A' B B' : SSet.{u}} {U : A ⟶ B} {U' : A' ⟶ B'} {s : A ⟶ A'} {s₀ : B ⟶ B'}
      (_ : s ≫ U' = U ≫ s₀) (e : A _⦋0⦌) (e' : A' _⦋0⦌) (_ : s.app _ e = e'),
      s₀.app _ (U.app _ e) = U'.app _ e' := fun n e e' he => by
    rw [← he]
    exact (congrArg (fun φ => φ.app _ e) n).symm
  have ha₀ := hz na eW eX ha
  have hb₀ := hz nb eW eY hb
  have hf₀ := hz nf eX eZ hf
  have hg₀ := hz ng eY eZ hg
  obtain ⟨_, _, pW, tW⟩ := isWeakEquivalence_coreMap_chains hUW.1 hUW.2 iW rfl j
  obtain ⟨_, _, pX, tX⟩ := isWeakEquivalence_coreMap_chains hUX.1 hUX.2 iX rfl j
  obtain ⟨_, _, pY, tY⟩ := isWeakEquivalence_coreMap_chains hUY.1 hUY.2 iY rfl j
  obtain ⟨_, _, pZ, tZ⟩ := isWeakEquivalence_coreMap_chains hUZ.1 hUZ.2 iZ rfl j
  have hw : ∀ n : ℕ, (ihom (Δ[n] : SSet.{u})).map a₀ ≫ (ihom (Δ[n] : SSet.{u})).map f₀ =
      (ihom (Δ[n] : SSet.{u})).map b₀ ≫ (ihom (Δ[n] : SSet.{u})).map g₀ := fun n => by
    rw [← CategoryTheory.Functor.map_comp, w₀, CategoryTheory.Functor.map_comp]
  have hF := fun n => (isHomotopyPullback_coreMap_iff_sset (hw n)).1 (h₀ n)
  have : Mono (firstVertex.{u} (j + 1)) := SSet.stdSimplex.isTerminalObj₀.mono_from _
  have := fibration_coreMap_pre (X := FW) (firstVertex.{u} (j + 1))
  have := fibration_coreMap_pre (X := FX) (firstVertex.{u} (j + 1))
  have := fibration_coreMap_pre (X := FY) (firstVertex.{u} (j + 1))
  have := fibration_coreMap_pre (X := FZ) (firstVertex.{u} (j + 1))
  have hi : ∀ {A B : SSet.{u}} (s : A ⟶ B) (x : A _⦋0⦌) (y : B _⦋0⦌) (h : s.app _ x = y),
      SSet.coreMap (chainsPush s h j) ≫ SSet.coreMap (chainsFrom y j).ι =
        SSet.coreMap (chainsFrom x j).ι ≫
          SSet.coreMap ((ihom (Δ[j + 1] : SSet.{u})).map s) := fun s x y h => by
    rw [← SSet.coreMap_comp, ← SSet.coreMap_comp, chainsPush, Subcomplex.lift_ι]
  have hC : IsHomotopyPullback (SSet.coreMap (chainsPush a₀ ha₀ j))
      (SSet.coreMap (chainsPush b₀ hb₀ j)) (SSet.coreMap (chainsPush f₀ hf₀ j))
      (SSet.coreMap (chainsPush g₀ hg₀ j)) :=
    isHomotopyPullback_fibres (isPullback_coreMap_chainsFrom _ j)
      (isPullback_coreMap_chainsFrom _ j) (isPullback_coreMap_chainsFrom _ j)
      (isPullback_coreMap_chainsFrom _ j) (hF (j + 1)) (hF 0)
      (coreMap_pre_comp (firstVertex (j + 1)) a₀).symm
      (coreMap_pre_comp (firstVertex (j + 1)) b₀).symm
      (coreMap_pre_comp (firstVertex (j + 1)) f₀).symm
      (coreMap_pre_comp (firstVertex (j + 1)) g₀).symm
      (corePoint_map a₀ ha₀) (corePoint_map b₀ hb₀) (corePoint_map f₀ hf₀) (corePoint_map g₀ hg₀)
      (hi _ _ _ ha₀) (hi _ _ _ hb₀) (hi _ _ _ hf₀) (hi _ _ _ hg₀)
  have hpush : ∀ {A A' B B' : SSet.{u}} {U : A ⟶ B} {U' : A' ⟶ B'} {s : A ⟶ A'} {s₀ : B ⟶ B'}
      (n : s ≫ U' = U ≫ s₀) {e : A _⦋0⦌} {e' : A' _⦋0⦌} (he : s.app _ e = e')
      (he₀ : s₀.app _ (U.app _ e) = U'.app _ e'),
      SSet.coreMap (chainsPush s he j) ≫ SSet.coreMap (chainsPush U' rfl j) =
        SSet.coreMap (chainsPush U (x := e) rfl j) ≫ SSet.coreMap (chainsPush s₀ he₀ j) := by
    intro A A' B B' U U' s s₀ n e e' he he₀
    rw [← SSet.coreMap_comp, ← SSet.coreMap_comp,
      chainsPush_comp _ _ _ _ n (show (U ≫ s₀).app _ e = U'.app _ e' from he₀) j,
      chainsPush_comp _ _ _ _ rfl (show (U ≫ s₀).app _ e = U'.app _ e' from he₀) j]
  have wE : chainsPush a ha j ≫ chainsPush f hf j = chainsPush b hb j ≫ chainsPush g hg j := by
    have hx : (a ≫ f).app _ eW = eZ := (congrArg (fun y => f.app _ y) ha).trans hf
    rw [chainsPush_comp _ _ _ _ rfl hx j, chainsPush_comp _ _ _ _ w.symm hx j]
  have hCE := (isHomotopyPullback_iff_of_isWeakEquivalence pW pX pY pZ (hpush na ha ha₀)
    (hpush nb hb hb₀) (hpush nf hf hf₀) (hpush ng hg hg₀)
    (by rw [← SSet.coreMap_comp, ← SSet.coreMap_comp, wE]) hC.w).2 hC
  have htail : ∀ {A B : SSet.{u}} (s : A ⟶ B) (x : A _⦋0⦌) (y : B _⦋0⦌) (h : s.app _ x = y),
      SSet.coreMap (chainsPush s h j) ≫ SSet.coreMap (chainsTail y j) =
        SSet.coreMap (chainsTail x j) ≫ SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map s) :=
    fun s x y h => by rw [← SSet.coreMap_comp, ← SSet.coreMap_comp, chainsPush_tail]
  have wj : (ihom (Δ[j] : SSet.{u})).map a ≫ (ihom (Δ[j] : SSet.{u})).map f =
      (ihom (Δ[j] : SSet.{u})).map b ≫ (ihom (Δ[j] : SSet.{u})).map g := by
    rw [← CategoryTheory.Functor.map_comp, w, CategoryTheory.Functor.map_comp]
  refine (isHomotopyPullback_coreMap_iff_sset wj).2 ?_
  exact (isHomotopyPullback_iff_of_isWeakEquivalence tW tX tY tZ (htail _ _ _ ha) (htail _ _ _ hb)
    (htail _ _ _ hf) (htail _ _ _ hg) hCE.w
    (by rw [← SSet.coreMap_comp, ← SSet.coreMap_comp, wj])).1 hCE

end HigherCat.Bridge
