/-
The self-intersection of the origin in the adjoint quotient is not classical.
-/
import Canon.Bridge.Proofs.InfinityCat.CoherentSliceDetection
import Canon.Bridge.Proofs.LanglandsStatement.LocalSystemsP1.NonClassical.Transport
import Canon.DerivedGeometry.ClassifyingStack
import Canon.Lemmas.DerivedGeometry.CorepresentedPoints
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Canon.Lemmas.InfinityCat.UniversalMapFactor
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.NonClassical.Detection
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.NonClassical.Diagonal
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.NonClassical.QuadraticInvariant

/-!
# The self-intersection of the origin is not classical

Let `G` be a nontrivial connected reductive group. If the fibre product by paths of the origin
`z : pt/G ⟶ g/G` with itself were equivalent to a classical stack, and trivial on classical
points, `z` would be a monomorphism. A family of points on a line in the Lie algebra whose
vertices are at the origin would then factor through `z`, and so an invariant function with
nonzero square on the line would vanish on it; on the family of a torus it does not.

## Main results

* `NonClassicalClause.not_isClassicalAmong`
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory SSet Limits DerivedGeometry
  InfinityCat InfinityCat.KanExtensions InfinityCat.CatTransfer CoherentNerve
open scoped MonoidalCategory

noncomputable section

namespace LanglandsStatement.LocalSystemsP1.NonClassicalClause

/-- Two edges of a quasicategory have a composite. -/
theorem nonempty_edge_trans {E : SSet.{u}} [Quasicategory E] {x y z : E _⦋0⦌}
    (f : SSet.Edge x y) (g : SSet.Edge y z) : Nonempty (SSet.Edge x z) := by
  have := quasicategory₂_truncation (E := E)
  obtain ⟨⟨L, -⟩⟩ := Truncated.Quasicategory₂.fill21 f.toTruncated g.toTruncated
  exact ⟨SSet.Edge.ofTruncated L⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]

/-- The self-intersection of the origin of the adjoint quotient of a nontrivial connected
reductive group is not classical when it is trivial on points over ordinary algebras. -/
theorem not_isClassicalAmong (hH : HopfAlgebra.IsReductive k H)
    (hnt : ¬ Function.Bijective (algebraMap k H))
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hL : IsDerivedStack (Prestack.Spec (lineAlgebra k)).obj) {BG Q : Prestack k}
    {η : (ClassicalPrestack.classifying (affineGroupFunctor k H)).animatedPoints ⟶ BG.obj}
    {η' : (adjointQuotient k H).animatedPoints ⟶ Q.obj} {z : BG.obj ⟶ Q.obj}
    (hη : IsClassifyingStack k H η) (hη' : SSet.IsUniversalMapTo IsDerivedStack η')
    (hz : AreNaturallyEquivalentOver Q.obj.hom (η ≫ z).left
      (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H) ≫ η').left)
    {X : Over (animatedAlgebras k)} (e : X ⟶ pathFibreProduct z z)
    (he : IsEquivalenceOver X.hom (pathFibreProduct z z).hom e.left)
    (hclass : AreNaturallyEquivalentOver (pathFibreProduct z z).hom
      (classicalPointsInclusion (pathFibreProduct z z) ≫ pathFibreProduct.fst z z ≫
        pathFibreProduct.lift (𝟙 BG.obj) (𝟙 BG.obj) rfl).left
      (classicalPointsInclusion (pathFibreProduct z z)).left) :
    ¬ IsClassicalAmong IsDerivedStack X := by
  intro hX
  have := animatedAlgebras.quasicategory k
  have hU : leftFibrations BG.proj := BG.property
  have hV : leftFibrations Q.proj := Q.property
  let W := Prestack.Spec (lineAlgebra k)
  have hW : leftFibrations W.proj := W.property
  have := hV.innerFibration
  have := hW.innerFibration
  have : Quasicategory Q.points := quasicategory_of_innerFibration Q.proj
  have : Quasicategory W.points := quasicategory_of_innerFibration W.proj
  have cQ := leftFibrations.isCoCartesianFibration hV
  have cW := leftFibrations.isCoCartesianFibration hW
  have hd := isEquivalenceOver_diagonal z IsDerivedStack hU hV hX e he hclass
  obtain ⟨l, f, f₀, c, hc, hlf, hlf₀, hzf, hl⟩ := exists_line_and_invariant hH hnt
  -- the line and the invariants on the stacks
  have ha₀ : IsInitial (initialPoint k : (ClassicalPrestack.affineLine k).obj) :=
    IsInitial.ofUniqueHom fromInitialPoint fun a m => by
      refine CategoryOfElements.ext _ _ _ (CommAlgCat.hom_ext (Polynomial.algHom_ext ?_))
      exact m.2.trans (Polynomial.aeval_X (R := k) (A := a.1) a.2).symm
  obtain ⟨η₁, h₁, hη₁⟩ := (ClassicalPrestack.affineLine k).exists_isUniversalMapTo_spec ha₀
    (fun _ => True) trivial
  obtain ⟨F, hF⟩ := (hη'.2.2 _ hW hL).exists_comp_areNaturallyEquivalentOver hW
    (ClassicalPrestack.animatedPointsMap f ≫ η₁)
  obtain ⟨F₀, hF₀⟩ := (hη'.2.2 _ hW hL).exists_comp_areNaturallyEquivalentOver hW
    (ClassicalPrestack.animatedPointsMap f₀ ≫ η₁)
  obtain ⟨a, ha⟩ := (hη₁.2.2 _ hV trivial).exists_comp_areNaturallyEquivalentOver hV
    (ClassicalPrestack.animatedPointsMap l ≫ η')
  have hext : ∀ (g : (adjointQuotient k H).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory) (G : Q.obj ⟶ W.obj),
      AreNaturallyEquivalentOver W.proj (η' ≫ G).left
          (ClassicalPrestack.animatedPointsMap g ≫ η₁).left →
        AreNaturallyEquivalentOver W.proj (η ≫ z ≫ G).left
            (nerveMap ((adjointQuotientZero k H).toFunctor ⋙ g.toFunctor) ≫ η₁.left) ∧
          AreNaturallyEquivalentOver W.proj (η₁ ≫ a ≫ G).left
            (nerveMap (l.toFunctor ⋙ g.toFunctor) ≫ η₁.left) := fun g G hG =>
    ⟨areNaturallyEquivalentOver_trans cW
        (areNaturallyEquivalentOver_comp_right G.left (Over.w G) hz)
        (areNaturallyEquivalentOver_comp_left (nerveMap (adjointQuotientZero k H).toFunctor) hG),
      areNaturallyEquivalentOver_trans cW
        (areNaturallyEquivalentOver_comp_right G.left (Over.w G) ha)
        (areNaturallyEquivalentOver_comp_left (nerveMap l.toFunctor) hG)⟩
  have hzF : AreNaturallyEquivalentOver W.proj (z ≫ F).left (z ≫ F₀).left := by
    have h := (hext f F hF).1
    rw [hzf] at h
    exact hη.areNaturallyEquivalentOver hW hL
      (areNaturallyEquivalentOver_trans cW h
        (areNaturallyEquivalentOver_symm cW (hext f₀ F₀ hF₀).1))
  -- the detecting family
  obtain ⟨θ, hθ, hwe, hM, hpoint⟩ := exists_transport k hT η₁ h₁
  obtain ⟨R, fam, ⟨ρ, hρ⟩, hfam⟩ := exists_detectingFamily k
  let P := resolvedObj k (polynomialAlgebra k)
  let T := Over.mk ((SSet.uliftFunctor.{u + 1}.map fam ≫ familyInSlice P R ≫ θ) ≫ W.proj)
  let ξ : T ⟶ W.obj := Over.homMk (SSet.uliftFunctor.{u + 1}.map fam ≫ familyInSlice P R ≫ θ) rfl
  let t : T.left _⦋0⦌ := ⟨⟨fun _ _ => 0, fun _ _ _ => (add_zero _).symm⟩⟩
  have ht : ∀ t' : T.left _⦋0⦌, t' = t := fun ⟨s⟩ => congrArg ULift.up
    (Subtype.ext (funext fun i => funext fun j => by
      rw [show i = 0 from Subsingleton.elim (α := Fin 1) _ _,
        show j = 0 from Subsingleton.elim (α := Fin 1) _ _]
      exact left_eq_add.1 (s.2 0 0 0)))
  let p₀ : (ClassicalPrestack.affineLine k).animatedPoints.left _⦋0⦌ :=
    ComposableArrows.mk₀ (ClassicalPrestack.affineLine.point k (CommAlgCat.of k k) 0)
  let x : BG.points _⦋0⦌ := η.left.app _ (trivialTorsor k H)
  obtain ⟨d⟩ : Nonempty (SSet.Edge (z.left.app _ x) (a.left.app _ (η₁.left.app _ p₀))) := by
    have h := areNaturallyEquivalentOver_comp_left
      (SSet.const (trivialTorsor k H) : (Δ[0] : SSet.{u + 1}) ⟶ _) hz
    have h' := areNaturallyEquivalentOver_comp_left
      (SSet.const p₀ : (Δ[0] : SSet.{u + 1}) ⟶ _) ha
    simp only [Over.comp_left, SSet.const_comp] at h h'
    have e₀ : (ClassicalPrestack.animatedPointsMap l).left.app _ p₀ =
        (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H)).left.app _
          (trivialTorsor k H) := ComposableArrows.ext₀ hl
    have h'' : AreNaturallyEquivalentOver Q.proj
        (SSet.const (a.left.app _ (η₁.left.app _ p₀)) : (Δ[0] : SSet.{u + 1}) ⟶ Q.points)
        (SSet.const (η'.left.app _ ((ClassicalPrestack.animatedPointsMap
          (adjointQuotientZero k H)).left.app _ (trivialTorsor k H)))) := e₀ ▸ h'
    obtain ⟨d, -⟩ := leftFibrations.exists_edge_of_equivalent
      (areNaturallyEquivalentOver_trans cQ h (areNaturallyEquivalentOver_symm cQ h''))
    exact ⟨d⟩
  obtain ⟨d'⟩ : Nonempty (SSet.Edge (η₁.left.app _ p₀) (ξ.left.app _ t)) := by
    obtain ⟨y, ⟨d₁⟩, ⟨d₂⟩⟩ := hpoint (CommAlgCat.of k k) 0
    obtain ⟨d₃, -⟩ := exists_edge_mapVertex
      ((resolvedSemifree k).map (evaluationHom (R := CommAlgCat.of k k) 0)) ρ
    obtain ⟨d₁₂⟩ := nonempty_edge_trans d₁ d₂
    obtain ⟨d₁₃⟩ := nonempty_edge_trans d₁₂ (d₃.map θ)
    refine ⟨d₁₃.ofEq rfl ?_⟩
    exact congrArg (fun s => θ.app _ ((familyInSlice P R).app _ (ULift.up s)))
      (hρ t.down).symm
  obtain ⟨d''⟩ := nonempty_edge_trans d (d'.map a.left)
  obtain ⟨ψ, hψ⟩ := pathFibreProduct.exists_comp_of_diagonal_of_edge hU hV hd (ξ ≫ a) t ht d''
  -- the two functions agree on the family
  have hkey : AreNaturallyEquivalentOver W.proj (ξ.left ≫ (a ≫ F).left)
      (ξ.left ≫ (a ≫ F₀).left) :=
    areNaturallyEquivalentOver_trans cW
      (areNaturallyEquivalentOver_symm cW
        (areNaturallyEquivalentOver_comp_right F.left (Over.w F) hψ))
      (areNaturallyEquivalentOver_trans cW (areNaturallyEquivalentOver_comp_left ψ.left hzF)
        (areNaturallyEquivalentOver_comp_right F₀.left (Over.w F₀) hψ))
  have : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have : ∀ A A' : (semifreeAlgebras k).Obj, KanComplex (sHom A A') :=
    fun A A' => kanComplex_mapsUnderForms A'.1 A.2
  have hside : ∀ (c : k) (g : (adjointQuotient k H).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory) (G : Q.obj ⟶ W.obj),
      AreNaturallyEquivalentOver W.proj (η' ≫ G).left
          (ClassicalPrestack.animatedPointsMap g ≫ η₁).left →
      l.toFunctor ⋙ g.toFunctor =
          (polynomialMap (Polynomial.C c * Polynomial.X ^ 2)).toFunctor →
        AreNaturallyEquivalentOver W.proj (ξ.left ≫ (a ≫ G).left)
          (SSet.uliftFunctor.{u + 1}.map (fam ≫ sPrecomp ((resolvedSemifree k).map
            (evaluationHom (R := polynomialAlgebra k) (Polynomial.C c * Polynomial.X ^ 2))) R) ≫
              familyInSlice P R ≫ θ) := fun c g G hG hg => by
    have h := (hext g G hG).2
    rw [hg] at h
    have := areNaturallyEquivalentOver_precomp (W := W.obj) hW hθ (a ≫ G) _
      (hM (Polynomial.C c * Polynomial.X ^ 2) (a ≫ G) h) fam
    refine cast (congrArg (AreNaturallyEquivalentOver W.proj · _) ?_) this
    exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (a ≫ G).left) (Category.assoc _ _ _)))
  exact hfam c hc (classOf_eq_of_areNaturallyEquivalentOver (W := W.obj) hW hθ hwe
    (areNaturallyEquivalentOver_trans cW (areNaturallyEquivalentOver_symm cW (hside c f F hF hlf))
      (areNaturallyEquivalentOver_trans cW hkey (hside 0 f₀ F₀ hF₀ hlf₀))))

end LanglandsStatement.LocalSystemsP1.NonClassicalClause

end
