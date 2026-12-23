/-
The differential character of a connection does not depend on the classifying map.
-/
import Canon.ChernSimons.Classical.Operations
import Canon.Lemmas.FurtherTheory.ChernSimons.CharacteristicHomotopy

/-!
# The differential character of a connection

`ChernSimons.pullbackCharacter` is read off from a classifying map. Over a manifold of dimension at
most three a connection has exactly one such character, and the characters are natural in maps of
bundles with connections.

* `ChernSimons.existsUnique_pullbackCharacter`: the character of a connection.
* `ChernSimons.pullbackCharacter_pushChain`: naturality.
-/

open Bundle MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

open FurtherTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X]
  [ChartedSpace HX X] [IsManifold IX ∞ X] [T2Space X] [SecondCountableTopology X]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X}
  [ChartedSpace HP P.E] [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX I IP}
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G} (hA : P.IsConnection I IP hP A)

/-- **A connection has exactly one differential character**: there are classifying maps, and all of
them give the same character. -/
theorem existsUnique_pullbackCharacter (hdim : Module.finrank ℝ EX ≤ 3) :
    ∃! χ : Manifold.differentialCharacters IX X 3,
      ∃ x : CharacteristicCocycle D hA, pullbackCharacter D x = χ := by
  obtain ⟨F, hF⟩ := D.exists_connectionMap IX (hdim.trans (by norm_num)) IP P hP A hA
  obtain ⟨x, -⟩ := CharacteristicCocycle.exists_of_map hA (UniversalCocycle.ofLevel D) hF.1 hF.2.1
  refine ⟨_, ⟨x, rfl⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨e, l, -, -, h⟩ := x.exists_eq_add_coboundary_of_finrank_le y hdim
  refine Subtype.ext (AddMonoidHom.ext fun z => ?_)
  let c : Manifold.SmoothSimplex IX X 3 →₀ ℤ :=
    ((Manifold.smoothSingularChainComplex IX X).iCycles 3).hom z
  have hc : Manifold.chainBoundary 2 c = 0 :=
    congrArg (fun g => g.hom z) ((Manifold.smoothSingularChainComplex IX X).iCycles_d 3 2)
  show ((y.cochain c : ℝ) : AddCircle (1 : ℝ)) = (x.cochain c : ℝ)
  rw [h, hc, map_zero, sub_zero, AddCircle.coe_sub, sub_eq_self]
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨e c, zsmul_one _⟩

variable {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold IY ∞ Y] {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y}
  [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E] {hQ : Q.IsSmooth IY I IQ}
  {B : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G} {hB : Q.IsConnection I IQ hQ B}

omit [FiniteDimensional ℝ EX] [T2Space X] [SecondCountableTopology X] in
/-- **Naturality.** A smooth map `f` that is covered by a map of bundles with connections carries
characters to characters. -/
theorem pullbackCharacter_pushChain [FiniteDimensional ℝ EY] [T2Space Y]
    [SecondCountableTopology Y] (hdim : Module.finrank ℝ EY ≤ 3)
    (φ : PrincipalBundle.connectionMaps A B) {f : Y → X} (hf : ContMDiff IY IX ∞ f)
    (hfφ : ∀ q, f (Q.proj q) = P.proj (φ.1 q)) (x : CharacteristicCocycle D hA)
    (y : CharacteristicCocycle D hB)
    {a : ((Manifold.smoothSingularChainComplex IY Y).cycles 3 : ModuleCat.{0} ℤ)}
    {b : ((Manifold.smoothSingularChainComplex IX X).cycles 3 : ModuleCat.{0} ℤ)}
    (hab : ((Manifold.smoothSingularChainComplex IX X).iCycles 3).hom b =
      Manifold.pushChain hf 3 (((Manifold.smoothSingularChainComplex IY Y).iCycles 3).hom a)) :
    (pullbackCharacter D y).1 a = (pullbackCharacter D x).1 b := by
  obtain ⟨z, hz⟩ := CharacteristicCocycle.exists_of_map hB (UniversalCocycle.ofLevel D)
    (x.contMDiff_map.comp φ.2.1) fun g q =>
      (congrArg x.map (φ.2.2.1 g q)).trans (x.map_smul g (φ.1 q))
  rw [(existsUnique_pullbackCharacter D hB hdim).unique ⟨y, rfl⟩ ⟨z, rfl⟩]
  refine congrArg (fun t : ℝ => (t : AddCircle (1 : ℝ))) ?_
  refine ((x.eq_pushChain z φ.2 hf hfφ fun q => congrFun hz q).2.2 _).trans ?_
  exact congrArg x.cochain hab.symm

end ChernSimons

end
