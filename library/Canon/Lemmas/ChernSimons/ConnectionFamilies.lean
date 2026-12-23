/-
Families of classifying maps of a connection.
-/
import Canon.ChernSimons.Classical.UniversalData
import Canon.Lemmas.Gauge.BundleProduct

/-!
# Families of classifying maps

Let `A` be a connection on `Q → Y`. The product bundle `X × Q → X × Y` has exactly one connection
with no component along `X` that is `A` on every slice, and the families of bundle maps with the
parameter manifold `X` are the classifying maps of this connection. Equivalently, every member of
the family is a classifying map of `A` and its points move in directions that the connection of
the target annihilates. For a discrete group every smooth family of bundle maps is one.

## Main results

* `PrincipalBundle.exists_connection_isConnectionFamily_iff`
* `PrincipalBundle.isConnectionFamily_iff_slice`
* `PrincipalBundle.isConnectionFamily_iff_of_subsingleton`
-/

open Bundle MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {B : Type} [TopologicalSpace B] {P : PrincipalBundle.{0} G B}
  [ChartedSpace HP P.E]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Y : Type} [TopologicalSpace Y] {Q : PrincipalBundle.{0} G Y}
  [ChartedSpace HQ Q.E]
  {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}

/-- A smooth map of `X × Q` is a family of bundle maps that pulls `Θ` back to `A` exactly when each
of its members is such a bundle map and `Θ` vanishes on the velocity of each of its points. -/
theorem isConnectionFamily_iff_slice {K : X × Q.E → P.E} (hK : ContMDiff (IX.prod IQ) IP ∞ K) :
    IsConnectionFamily IX Θ A K ↔ (∀ x, (fun q => K (x, q)) ∈ connectionMaps Θ A) ∧
      ∀ x q (v : TangentSpace IX x), Θ (K (x, q)) (mfderiv IX IP (fun x => K (x, q)) x v) = 0 := by
  have hd (z : X × Q.E) : MDifferentiableAt (IX.prod IQ) IP K z := hK.mdifferentiableAt (by simp)
  have hs (x : X) : ContMDiff IQ IP ∞ fun q => K (x, q) :=
    hK.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨fun h => ⟨fun x => ⟨hs x, fun g q => h.2.1 g x q, fun q => ?_⟩, fun x q v => ?_⟩,
    fun h => ⟨hK, fun g x q => (h.1 x).2.1 g q, fun z => ?_⟩⟩
  · refine ContinuousLinearMap.ext fun w => ?_
    have e := DFunLike.congr_fun (h.2.2 (x, q)) ((0, w) : EX × EQ)
    rw [mfderiv_snd] at e
    refine Eq.trans (congrArg (Θ (K (x, q))) ?_) e
    refine Eq.trans ?_ (mfderiv_prod_eq_add_apply (hd (x, q)) (v := ((0, w) : EX × EQ))).symm
    exact ((congrArg (· + _) (map_zero _)).trans (zero_add _)).symm
  · have e := DFunLike.congr_fun (h.2.2 (x, q)) ((v, 0) : EX × EQ)
    rw [mfderiv_snd] at e
    refine Eq.trans (congrArg (Θ (K (x, q))) ?_) (e.trans (map_zero (A q)))
    refine Eq.trans ?_ (mfderiv_prod_eq_add_apply (hd (x, q)) (v := ((v, 0) : EX × EQ))).symm
    exact ((congrArg (_ + ·) (map_zero _)).trans (add_zero _)).symm
  · refine ContinuousLinearMap.ext fun w => ?_
    rw [mfderiv_snd]
    refine (congrArg (Θ (K z)) (mfderiv_prod_eq_add_apply (hd z))).trans ?_
    refine (map_add (Θ (K z)) _ _).trans ?_
    exact (congrArg₂ (· + ·) (h.2 z.1 z.2 w.1)
      (DFunLike.congr_fun ((h.1 z.1).2.2 z.2) w.2)).trans (zero_add _)

/-- For a group without infinitesimal elements, such as a discrete group, the families of bundle
maps are the smooth maps that commute with the action. -/
theorem isConnectionFamily_iff_of_subsingleton [Subsingleton E] {K : X × Q.E → P.E} :
    IsConnectionFamily IX Θ A K ↔
      ContMDiff (IX.prod IQ) IP ∞ K ∧ ∀ (g : G) x q, K (x, op g • q) = op g • K (x, q) :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun _ =>
    ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := E) _ _⟩⟩

attribute [local instance] prodTotalChartedSpace isManifold_prodTotal in
/-- **Families of bundle maps are classifying maps of one connection.** The product bundle
`X × Q → X × Y` has exactly one connection that has no component along `X` and is the connection
`A` on every slice, and a map of `X × Q` is a family of bundle maps that pulls `Θ` back to `A`
exactly when it is a classifying map of this connection. -/
theorem exists_connection_isConnectionFamily_iff [LieGroup I ∞ G] [IsManifold IQ ∞ Q.E]
    {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type} [TopologicalSpace HY]
    {IY : ModelWithCorners ℝ EY HY} [ChartedSpace HY Y] [IsManifold IY ∞ Y] [IsManifold IX ∞ X]
    {hQ : Q.IsSmooth IY I IQ} (hA : Q.IsConnection I IQ hQ A) :
    ∃ C : (Q.prod X (Homeomorph.refl (X × Y))).connections I (IX.prod IQ) (hQ.prod IX X),
      (∀ C' : (Q.prod X (Homeomorph.refl (X × Y))).connections I (IX.prod IQ) (hQ.prod IX X),
        C' = C ↔ ∀ (x : X) (q : Q.E),
          (∀ v : EX, C'.1 (x, q) ((v, 0) : EX × EQ) = 0) ∧
            ∀ w : EQ, C'.1 (x, q) ((0, w) : EX × EQ) = A q w) ∧
        ∀ K : X × Q.E → P.E, IsConnectionFamily IX Θ A K ↔
          K ∈ connectionMaps Θ C.1 := by
  have hC (x : X) (q : Q.E) (v : EX) (w : EQ) :
      (A q ∘L mfderiv (IX.prod IQ) IQ (Prod.snd : X × Q.E → Q.E) (x, q)) ((v, w) : EX × EQ) =
        A q w := by
    rw [mfderiv_snd]
    rfl
  refine ⟨⟨_, hA.prod IX X⟩, fun C' => ⟨?_, fun h => Subtype.ext (funext fun z =>
    ContinuousLinearMap.ext fun u => ?_)⟩, fun K => ⟨fun h => ⟨h.1, fun g z => h.2.1 g z.1 z.2,
      h.2.2⟩, fun h => ⟨h.1, fun g x q => h.2.1 g (x, q), h.2.2⟩⟩⟩
  · rintro rfl x q
    exact ⟨fun v => (hC x q v 0).trans (map_zero (A q)), fun w => hC x q 0 w⟩
  · obtain ⟨x, q⟩ := z
    obtain ⟨v, w⟩ := u
    refine Eq.trans ?_ (hC x q v w).symm
    let L : EX × EQ →L[ℝ] GroupLieAlgebra I G := C'.1 (x, q)
    have e : ((v, w) : EX × EQ) = (v, 0) + (0, w) := by simp
    refine (congrArg L e).trans ((map_add L _ _).trans ?_)
    exact (congrArg₂ (· + ·) ((h x q).1 v) ((h x q).2 w)).trans (zero_add _)

end PrincipalBundle
