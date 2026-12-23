import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.CategoryTheory.Triangulated.CompactElements
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.BoundedBelowFinite
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoherentOfCover
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.TStructure
import Canon.Lemmas.DerivedGeometry.IndCoherent.QCohColimits

/-!
# Homology classes of bounded below sheaves come from coherent sheaves

On a scheme with a finite cover by affine charts, suppose quasi-coherent sheaves are compactly
generated and the values of compact sheaves at the charts are bounded below with finite homology.
An element of a homological functor at a sheaf `Y` in degrees at least `m` comes from a compact
sheaf mapping to `Y`; that map factors through the truncation of the compact sheaf in degrees at
least `m`, which is coherent.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 1.2.

## Main results

* `DerivedGeometry.Prestack.exists_coherent_element`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite InfinityFoundations
  InfinityCat
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- An exact functor to modules over a vertex carries a triangle `X ⟶ P ⟶ Y`, with `X` without
homology below `c` and `Y` without homology from `c` on, to one with coherent last term, if the
middle one is bounded below with finite homology. -/
theorem forall_isCoherent_of_boundedBelowFinite {C : SSet.{u + 1}} [Quasicategory C]
    [HasShift (hoFunctor.obj C) ℤ] [HasZeroObject (hoFunctor.obj C)]
    [Preadditive (hoFunctor.obj C)] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
    [Pretriangulated (hoFunctor.obj C)]
    {φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))}
    (hdist : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    {w : (DGAlgebra k) _⦋0⦌} [IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf w).1)]
    (G : C ⟶ (underlying (modProj w) : SSet.{u + 1}))
    (hG : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u + 1}) G)
    (hG₀ : ∀ x, IsZeroVertex C x →
      IsZeroVertex (underlying (modProj w) : SSet.{u + 1}) (G.app _ x))
    {X P Y : hoFunctor.obj C} {f : X ⟶ P} {g : P ⟶ Y} {h : Y ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang _) {c : ℤ}
    (hlow : ∀ m, m < c → ∀ a,
      ((tupleOf (G.app _ X.as.as).1.1).obj a).toDGModule.HomologyVanishes m)
    (hhigh : ∀ m, c ≤ m → ∀ a,
      ((tupleOf (G.app _ Y.as.as).1.1).obj a).toDGModule.HomologyVanishes m)
    (hmid : boundedBelowFiniteValues w (hoObj (G.app _ P.as.as))) :
    ∀ a, ((tupleOf (G.app _ Y.as.as).1.1).obj a).toDGModule.IsCoherent := by
  have := (isStableCategory_underlying_modProj (v := w)).quasicategory
  obtain ⟨D, hD, ⟨e⟩⟩ := (hdist _).1 hT
  have hv : ∀ a b, (cofiberShapeSquare D 2).app _ (unitSquareVertex a b) =
      D.app _ (cofiberShapeVertex a.castSucc b) := fun a b => by
    refine congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => ?_) rfl)
    fin_cases a <;> rfl
  let z := cofiberShapeSquare D 2 ≫ G
  let F := (hoFunctor.map G).toFunctor
  have iX : hoObj (G.app _ X.as.as) ≅ hoObj (z.app _ (unitSquareVertex 0 0)) :=
    F.mapIso (Triangle.π₁.mapIso e ≪≫ eqToIso (congrArg hoObj (hv 0 0).symm))
  have iP : hoObj (G.app _ P.as.as) ≅ hoObj (z.app _ (unitSquareVertex 1 0)) :=
    F.mapIso (Triangle.π₂.mapIso e ≪≫ eqToIso (congrArg hoObj (hv 1 0).symm))
  have iY : hoObj (G.app _ Y.as.as) ≅ hoObj (z.app _ (unitSquareVertex 1 1)) :=
    F.mapIso (Triangle.π₃.mapIso e ≪≫ eqToIso (congrArg hoObj (hv 1 1).symm))
  have hz : IsZeroVertex (underlying (modProj w) : SSet.{u + 1})
      (z.app _ (unitSquareVertex 0 1)) :=
    hG₀ _ ((congrArg (IsZeroVertex C) (hv 0 1)).mpr hD.isZero_lower)
  have hpo := isPushoutSquare_comp_of_preserves hG hD.isPushout_left
  obtain ⟨⟨b, hb⟩, hfin⟩ := isClosedUnderIsomorphisms_boundedBelowFiniteValues.of_iso iP hmid
  have hX : ∀ m, m < c → ∀ a,
      ((tupleOf (z.app _ (unitSquareVertex 0 0)).1.1).obj a).toDGModule.HomologyVanishes m :=
    fun m hm => forall_homologyVanishes_of_iso iX (hlow m hm)
  have hvan : ∀ n, n < min b c → ∀ a,
      ((tupleOf (G.app _ Y.as.as).1.1).obj a).toDGModule.HomologyVanishes n := fun n hn =>
    forall_homologyVanishes_of_iso iY.symm (homologyVanishes_of_isPushoutSquare_fibre
      (z := z) hz hpo (hX _ (by omega)) fun a => hb a _ (by omega))
  refine fun a => ⟨⟨min b c, c, fun n hn => hn.elim (fun hn => hvan n hn a)
    fun hn => hhigh n hn.le a⟩, fun n => ?_⟩
  by_cases hn : c ≤ n
  · exact (hhigh n hn a).hasFiniteHomology
  · exact forall_tupleOf_of_retract ⟨iY.hom, iY.inv, iY.hom_inv_id⟩
      (fun M => M.HasFiniteHomology n) (fun g h hgh hN => hN.of_maps g h hgh)
      (hasFiniteHomology_of_isPushoutSquare_fibre (z := z) hz hpo
        (fun a => (hX _ (by omega) a).hasFiniteHomology) fun a => hfin a n) a

namespace Prestack

variable {Z : Prestack k}
  [HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  {ψ : SuspensionIso (QCoh Z : SSet.{u + 1})
    (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) (1 : ℤ))}
  (hdist : ∀ T : Triangle (hoFunctor.obj (QCoh Z : SSet.{u + 1})),
    T ∈ distTriang _ ↔ IsCofiberTriangle ψ T)

include hdist

variable [CategoryTheory.IsTriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [HasCoproducts.{u} (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [LocallySmall.{u} (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]

/-- **Elements at bounded below sheaves come from coherent sheaves.** -/
theorem exists_coherent_element (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hZ : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
    {κ : Type w} [Finite κ] {c : κ → AffineChart Z}
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
      ∃ i, Nonempty (Edge (c i).1.1.1 x))
    (hbasic : ∀ (y : AffineChart Z) (a : y.algebra.1.zeroCycles),
      ∃ (z : AffineChart Z) (h : z.algebra.1 = Localisation.algebra a),
        IsChartMap y z (Localisation.incl a ≫ eqToHom h.symm) ∧
        ∀ p, Nonempty (Edge z.1.1.1 p) ↔ ∃ e : Edge y.1.1.1 p,
          IsUnit ((pointMap (animatedAlgebras.piZero k) Z.proj e).hom
            (y.piZeroEquiv (CommDGAlgCat.toZeroHomology _ a))))
    {t : TStructure (hoFunctor.obj (QCoh Z : SSet.{u + 1}))}
    {Q : Set ((QCoh Z : SSet.{u + 1}) _⦋0⦌)}
    (hle : connectiveSheaves Z = {F | t.le 0 (hoObj F)}) (hge : ∀ F, t.ge 0 (hoObj F) ↔ F ∈ Q)
    (hQ : ∀ F ∈ Q, ∀ i a (n : ℤ), 0 < n →
      ((valueTuple Z F (c i).1).obj a).toDGModule.HomologyVanishes n)
    {γ : Type u} (G : γ → hoFunctor.obj (QCoh Z : SSet.{u + 1}))
    (hG : ∀ a, factorsFiniteSums.{u} _ (G a))
    (hgen : ∀ X, (∀ (a : γ) (n : ℤ) (f : (G a)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (hcpt : ∀ X, factorsFiniteSums.{u} _ X → ∀ i, boundedBelowFiniteValues _
      ((hoFunctor.map (underlyingEvaluation Z (c i).1)).toFunctor.obj X))
    (h : (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ⥤ AddCommGrpCat.{v}) [h.IsHomological]
    (hsupp : ∀ (J : Type u) (W : J → (hoFunctor.obj (QCoh Z : SSet.{u + 1}))) (x : h.obj (∐ W)),
      ∃ s : Finset J, x = ∑ i ∈ s, h.map (CompactLocalizing.proj W i ≫ Sigma.ι W i) x)
    (Y : hoFunctor.obj (QCoh Z : SSet.{u + 1})) (m : ℤ) (hY : t.ge m Y) (x : h.obj Y) :
    ∃ s ∈ coherentObjects Z, ∃ (f : hoObj s ⟶ Y) (z : h.obj (hoObj s)), h.map f z = x := by
  have hD := isStableCategory_qcoh Z
  have := hD.quasicategory
  obtain ⟨P, hP, g, z, hz⟩ := exists_compact_element hsupp G hG hgen Y x
  obtain ⟨X, S, hX, hS, f₁, f₂, f₃, hTr⟩ := t.exists_triangle P (m - 1) m (by omega)
  obtain ⟨f, hf⟩ : ∃ f : S ⟶ Y, g = f₂ ≫ f := Triangle.yoneda_exact₂ _ hTr g
    (t.zero_of_isLE_of_isGE (f₁ ≫ g) (m - 1) m (by omega) ⟨hX⟩ ⟨hY⟩)
  have hcoh : ∀ i a, ((valueTuple Z S.as.as (c i).1).obj a).toDGModule.IsCoherent := fun i => by
    have hM := isStableCategory_underlying_modProj (v := (dgPoints.algebra Z).app _ (c i).1)
    have := hM.quasicategory
    have hev := preservesSmallColimits_underlyingEvaluation Z (c i).1
    have hG₀ := fun x (hx : IsZeroVertex (QCoh Z : SSet.{u + 1}) x) =>
      isZeroVertex_app_of_preservesSmallColimits hev hM.exists_zero hx
    have hG' : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u + 1})
        (underlyingEvaluation Z (c i).1) :=
      (preservesSmallColimits_iff _).1 hev _ fun _ => inferInstance
    have := isNoetherianRing_zeroHomology_of_isAffineOpenPoint hZ (c i).1 (c i).2
    refine forall_isCoherent_of_boundedBelowFinite hdist (underlyingEvaluation Z (c i).1) hG' hG₀
      hTr (c := 1 - m) (fun n hn => ?_) (fun n hn => ?_) (hcpt P hP i)
    · have h₁ : (X⟦m - 1⟧).as.as ∈ connectiveSheaves Z := by
        rw [hle]
        exact t.le_shift (m - 1) (m - 1) 0 (add_zero _) X hX
      have h₂ := (forall_homologyVanishes_shift_iff ψ hD (underlyingEvaluation Z (c i).1) hG' hG₀
        X (m - 1) (n + (m - 1))).1 fun a => h₁ (c i).1 a _ (by omega)
      rw [add_sub_cancel_right] at h₂
      exact h₂
    · have h₁ := hQ _ ((hge (S⟦m⟧).as.as).1 (t.ge_shift m m 0 (add_zero _) S hS)) i
      have h₂ := (forall_homologyVanishes_shift_iff ψ hD (underlyingEvaluation Z (c i).1) hG' hG₀
        S m (n + m)).1 fun a => h₁ a _ (by omega)
      rw [add_sub_cancel_right] at h₂
      exact h₂
  refine ⟨S.as.as, mem_coherentObjects_of_charts hT hcov hbasic hcoh, f, h.map f₂ z, ?_⟩
  exact (ConcreteCategory.congr_hom ((h.map_comp f₂ f).symm.trans (congrArg h.map hf.symm)) z).trans hz

end Prestack

end DerivedGeometry

end
