/-
The relative character variety and its discrete model.
-/
import Canon.Lemmas.ComplementaryLemmas.RelativeCharacterVariety.EdgePaths
import Canon.Lemmas.ComplementaryLemmas.RelativeCharacterVariety.Points
import Canon.Lemmas.ComplementaryLemmas.RelativeCharacterVariety.Presentation

/-!
# The relative character variety and its discrete model

Let every component of a marked surface have an arc on its boundary. The gauge transformations then
allow one to replace each path by one between the midpoints of arcs, so the coinvariant functions
are the polynomials in the matrices of such paths. For a presentation of the groupoid on the
midpoints this identifies the relative character variety with the discrete representation space.

## Main results

* `ComplementaryLemmas.RelativeCharacter.exists_retraction`: the retraction to the coinvariant functions.
* `ComplementaryLemmas.RelativeCharacter.generatorMatrices_injective`: a point is determined by the
  matrices of generators.
* `ComplementaryLemmas.RelativeCharacter.range_generatorMatrices`: its range.
-/

noncomputable section

open Set unitInterval CategoryTheory MvPolynomial Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace ComplementaryLemmas.RelativeCharacter

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : ArcMarkedSurface 𝓝 F} {k : Type*} [Field k]

/-- Every point is joined to the midpoint of an arc, inside the arcs if it lies on one. -/
theorem exists_basePath (hS : ∀ v, ∃ a, Joined (S.basepoint a) v) :
    ∃ (e : F → S.Edge) (p : ∀ v, Path (S.basepoint (e v)) v),
      ∀ v ∈ ⋃ a, range (S.edge a), ∀ t, p v t ∈ ⋃ a, range (S.edge a) := by
  have : ContractibleSpace I := Convex.contractibleSpace (convex_Icc (0 : ℝ) 1) ⟨0, by simp⟩
  have h : ∀ v, ∃ (a : S.Edge) (p : Path (S.basepoint a) v), v ∈ ⋃ a, range (S.edge a) →
      ∀ t, p t ∈ ⋃ a, range (S.edge a) := fun v => by
    by_cases hv : v ∈ ⋃ a, range (S.edge a)
    · obtain ⟨a, s, rfl⟩ := mem_iUnion.1 hv
      obtain ⟨q⟩ : Joined (⟨1 / 2, by norm_num, by norm_num⟩ : I) s := PathConnectedSpace.joined _ _
      exact ⟨a, q.map (S.edge a).continuous, fun _ t => mem_iUnion.2 ⟨a, q t, rfl⟩⟩
    · obtain ⟨a, ⟨p⟩⟩ := hS v
      exact ⟨a, p, fun h => (hv h).elim⟩
  choose e p hp using h
  exact ⟨e, p, hp⟩

/-- The functor to the groupoid on the midpoints of the arcs that is given by paths from the
midpoints. -/
def baseFunctor (e : F → S.Edge) (p : ∀ v, Path (S.basepoint (e v)) v) :
    FundamentalGroupoid F ⥤ S.FundamentalGroupoid where
  obj x := e x.as
  map {x y} f := InducedCategory.homMk
    (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (p x.as)) ≫ f ≫
      Groupoid.inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (p y.as))))
  map_id x := InducedCategory.hom_ext <| by
    rw [Category.id_comp, Groupoid.comp_inv]
    rfl
  map_comp f g := InducedCategory.hom_ext <| by
    simp only [InducedCategory.homMk, InducedCategory.comp_hom, Category.assoc,
      Groupoid.inv_eq_inv, IsIso.inv_hom_id_assoc]

section

variable {e : F → S.Edge} {p : ∀ v, Path (S.basepoint (e v)) v}
  (hp : ∀ v ∈ ⋃ a, range (S.edge a), ∀ t, p v t ∈ ⋃ a, range (S.edge a))

include hp

/-- A path inside the arcs is replaced by a trivial one. -/
theorem map_baseFunctor_path {G : Type*} [Group G] (ρ : S.FundamentalGroupoid ⥤ SingleObj G)
    {x y : F} (q : Path x y) (hq : ∀ t, q t ∈ ⋃ a, range (S.edge a)) :
    groupValue ρ ((baseFunctor e p).map
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q))) = 1 := by
  have hx : x ∈ ⋃ a, range (S.edge a) := by simpa only [Path.source] using hq 0
  have hy : y ∈ ⋃ a, range (S.edge a) := by simpa only [Path.target] using hq 1
  refine map_pathClass_eq_one ρ ((p x).trans (q.trans (p y).symm)) (range_subset_iff.1 ?_)
  rw [Path.trans_range, Path.trans_range, Path.symm_range]
  exact union_subset (range_subset_iff.2 (hp x hx))
    (union_subset (range_subset_iff.2 hq) (range_subset_iff.2 (hp y hy)))

/-- A path between the midpoints of arcs is replaced by one with the same values. -/
theorem map_baseFunctor_hom {G : Type*} [Group G] (ρ : S.FundamentalGroupoid ⥤ SingleObj G)
    {a b : S.FundamentalGroupoid} (f : a ⟶ b) :
    groupValue ρ ((baseFunctor e p).map f.hom) = groupValue ρ f := by
  have h : ∀ c : S.FundamentalGroupoid, groupValue ρ (ArcMarkedSurface.pathClass (S := S)
      (a := e (S.basepoint c)) (b := c) (p (S.basepoint c))) = 1 := fun c =>
    map_pathClass_eq_one ρ _ (hp _ (mem_iUnion.2 ⟨c, _, rfl⟩))
  have hf : (baseFunctor e p).map f.hom ≫ ArcMarkedSurface.pathClass (S := S)
      (a := e (S.basepoint b)) (b := b) (p (S.basepoint b)) = ArcMarkedSurface.pathClass (S := S)
      (a := e (S.basepoint a)) (b := a) (p (S.basepoint a)) ≫ f := InducedCategory.hom_ext <| by
    simp only [baseFunctor, ArcMarkedSurface.pathClass, InducedCategory.homMk,
      InducedCategory.comp_hom, Category.assoc, Groupoid.inv_eq_inv, IsIso.inv_hom_id,
      Category.comp_id]
  have h' := (groupValue_comp ρ _ _).symm.trans
    ((congrArg (groupValue ρ) hf).trans (groupValue_comp ρ _ _))
  exact (one_mul _).symm.trans (((congrArg (· * _) (h b)).symm.trans h').trans
    ((congrArg (_ * ·) (h a)).trans (mul_one _)))

variable (k) in
/-- There is a retraction of the functions on `R_SL₂(Σ)` to the coinvariant ones that replaces each
path by the corresponding path between midpoints of arcs. -/
theorem exists_retraction :
    ∃ r : S.RepresentationCoordinateRing k →ₐ[k] characterCoordinateRing k S,
    (∀ f : characterCoordinateRing k S, r f = f) ∧
      ∀ {x y : FundamentalGroupoid F} (f : x ⟶ y) (i j : Fin 2),
        (r (Ideal.Quotient.mk _ (X (⟨x, y, f⟩, i, j))) : S.RepresentationCoordinateRing k) =
          Ideal.Quotient.mk _ (X (⟨_, _, ((baseFunctor e p).map f).hom⟩, i, j)) := by
  let U := pointRepresentation (AlgHom.id k (S.RepresentationCoordinateRing k))
  let g : F → SL(2, S.RepresentationCoordinateRing k) := fun v =>
    (groupValue U (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (p v))))⁻¹
  have hg : ∀ a t, g (S.edge a t) = 1 := fun a t => by
    refine inv_eq_one.2 (Subtype.ext ?_)
    exact S.map_representationCoordinateRing_path _ _ (hp _ (mem_iUnion.2 ⟨a, t, rfl⟩))
  let Φ := gaugeChange g hg (AlgHom.id k (S.RepresentationCoordinateRing k))
  have hΦ : ∀ {x y : FundamentalGroupoid F} (f : x ⟶ y) (i j : Fin 2),
      Φ (Ideal.Quotient.mk _ (X (⟨x, y, f⟩, i, j))) =
        Ideal.Quotient.mk _ (X (⟨_, _, ((baseFunctor e p).map f).hom⟩, i, j)) := by
    intro x y f i j
    have h : pointMatrix Φ f = groupValue U ((baseFunctor e p).map f).hom := by
      have hU : ∀ {u v w z : FundamentalGroupoid F} (a : u ⟶ v) (b : v ⟶ w) (c : z ⟶ w),
          groupValue U (a ≫ b ≫ Groupoid.inv c) =
            (groupValue U c)⁻¹ * groupValue U b * groupValue U a := fun a b c => by
        rw [groupValue_comp, groupValue_comp, groupValue_inv]
      rw [pointMatrix_gaugeChange, inv_inv]
      exact (hU _ _ _).symm
    exact congrFun (congrFun (congrArg Subtype.val h) i) j
  refine ⟨AlgHom.codRestrict Φ _ fun f => ?_, fun f => Subtype.ext ?_, hΦ⟩
  · obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective f
    induction P using MvPolynomial.induction_on with
    | C c =>
      exact (congrArg (· ∈ characterCoordinateRing k S)
        ((Φ.comp (Ideal.Quotient.mkₐ k (S.representationIdeal k))).commutes c)).mpr
          (Subalgebra.algebraMap_mem _ c)
    | add P Q hP hQ =>
      rw [map_add, map_add]
      exact add_mem hP hQ
    | mul_X P x hP =>
      rw [map_mul, map_mul]
      refine mul_mem hP ?_
      obtain ⟨⟨x, y, f⟩, i, j⟩ := x
      rw [hΦ]
      exact mk_X_mem_characterCoordinateRing _ i j
  · exact gaugeChange_apply_of_mem g hg _ f.2

end

/-- The matrices `x(M(β_i))` of paths `β_i` between midpoints of arcs, for a point `x` of
`X_SL₂(Σ)`. -/
def generatorMatrices (G : S.GroupoidGenerators) (x : S.GaugeQuotient k) (i : G.ι) : SL(2, k) :=
  let N : Matrix (Fin 2) (Fin 2) (characterCoordinateRing k S) := fun p q =>
    ⟨_, mk_X_mem_characterCoordinateRing
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (G.path i))) p q⟩
  have hN : N.det = 1 := Subtype.ext <| ((characterCoordinateRing k S).val.map_det N).trans
    (S.det_map_representationCoordinateRing (AlgHom.id k _) _)
  ⟨x.mapMatrix N, by rw [← AlgHom.map_det, hN, map_one]⟩

/-- The class in `X_SL₂(Σ)` of a point of `R_SL₂(Σ)`. -/
def characterClass (φ : S.RepresentationCoordinateRing k →ₐ[k] k) : S.GaugeQuotient k :=
  φ.comp (characterCoordinateRing k S).val

/-- The representation of the groupoid on the midpoints of the arcs that belongs to a point. -/
def baseRepresentation (φ : S.RepresentationCoordinateRing k →ₐ[k] k) :
    S.FundamentalGroupoid ⥤ SingleObj SL(2, k) :=
  inducedFunctor _ ⋙ pointRepresentation φ

variable (hS : ∀ v, ∃ a, Joined (S.basepoint a) v)

include hS

/-- Every point of `X_SL₂(Σ)` is the class of a point of `R_SL₂(Σ)`. -/
theorem exists_eq_characterClass (x : S.GaugeQuotient k) : ∃ φ, x = characterClass φ := by
  obtain ⟨e, p, hp⟩ := exists_basePath hS
  obtain ⟨r, hr, -⟩ := exists_retraction k hp
  exact ⟨x.comp r, AlgHom.ext fun f => congrArg x (hr f).symm⟩

/-- Two points of `R_SL₂(Σ)` that agree on the paths between the midpoints of arcs have the same
class in `X_SL₂(Σ)`. -/
theorem characterClass_eq {φ φ' : S.RepresentationCoordinateRing k →ₐ[k] k}
    (h : ∀ {a b : S.FundamentalGroupoid} (f : a ⟶ b), groupValue (baseRepresentation φ) f =
      groupValue (baseRepresentation φ') f) : characterClass φ = characterClass φ' := by
  obtain ⟨e, p, hp⟩ := exists_basePath hS
  obtain ⟨r, hr, hX⟩ := exists_retraction k hp
  have key : (characterClass φ).comp r = (characterClass φ').comp r := by
    refine Ideal.Quotient.algHom_ext _ (algHom_ext ?_)
    rintro ⟨⟨x, y, f⟩, i, j⟩
    refine (congrArg φ (hX f i j)).trans (Eq.trans ?_ (congrArg φ' (hX f i j)).symm)
    exact congrFun (congrFun (congrArg Subtype.val (h ((baseFunctor e p).map f))) i) j
  ext f
  rw [← hr f]
  exact DFunLike.congr_fun key f.1

/-- Every representation of the groupoid on the midpoints of the arcs belongs to a point of
`X_SL₂(Σ)`. -/
theorem exists_generatorMatrices_eq (ρ : S.FundamentalGroupoid ⥤ SingleObj SL(2, k)) :
    ∃ x : S.GaugeQuotient k, ∀ (G : S.GroupoidGenerators) (i : G.ι),
      generatorMatrices G x i = groupValue ρ (ArcMarkedSurface.pathClass (G.path i)) := by
  obtain ⟨e, p, hp⟩ := exists_basePath hS
  exact ⟨characterClass (representationPoint (baseFunctor e p ⋙ ρ) fun x y q hq =>
    map_baseFunctor_path hp ρ q hq), fun G i =>
      (pointMatrix_representationPoint (baseFunctor e p ⋙ ρ) _ _).trans
        (map_baseFunctor_hom hp ρ (ArcMarkedSurface.pathClass (G.path i)))⟩

/-- A point of `X_SL₂(Σ)` is determined by the matrices of generators of the groupoid on the
midpoints of the arcs, when there is an arc on every component. -/
theorem generatorMatrices_injective (G : S.GroupoidGenerators) (hG : G.IsGenerating) :
    Function.Injective (generatorMatrices G : S.GaugeQuotient k → G.ι → SL(2, k)) := by
  intro x y h
  obtain ⟨φ, rfl⟩ := exists_eq_characterClass hS x
  obtain ⟨φ', rfl⟩ := exists_eq_characterClass hS y
  exact characterClass_eq hS (map_eq_of_isGenerating G hG (baseRepresentation φ)
    (baseRepresentation φ') (congrFun h))

/-- The matrices of generators at the points of `X_SL₂(Σ)` are all that satisfy the relations, when
there is an arc on every component. -/
theorem range_generatorMatrices (G : S.GroupoidGenerators) {κ : Type} {base : κ → G.Vertex}
    {word : ∀ j, @Quiver.Path (Quiver.Symmetrify G.Vertex) _ (base j) (base j)}
    (hG : G.IsPresentation base word) :
    range (generatorMatrices G : S.GaugeQuotient k → G.ι → SL(2, k)) =
      ArcMarkedSurface.GroupoidGenerators.representationSpace k S G base word := by
  refine Subset.antisymm ?_ fun c hc => ?_
  · rintro _ ⟨x, rfl⟩ j
    obtain ⟨φ, rfl⟩ := exists_eq_characterClass hS x
    have h := lift_prefunctor_comp G (baseRepresentation φ)
      (c := generatorMatrices G (characterClass φ)) fun _ => rfl
    have hw := (hG.2.2 (G.wordHom (word j)) (𝟙 _)).2
      (CategoryTheory.Quotient.sound _ (ArcMarkedSurface.GroupoidGenerators.relationRel.rel j))
    exact ((Functor.congr_hom h (G.wordHom (word j))).trans
      ((Category.id_comp _).trans (Category.comp_id _))).symm.trans
        ((congrArg (baseRepresentation φ).map hw).trans
          ((Quiver.FreeGroupoid.lift G.prefunctor ⋙ baseRepresentation φ).map_id _))
  · obtain ⟨ρ, hρ⟩ := exists_representation G hG c hc
    obtain ⟨x, hx⟩ := exists_generatorMatrices_eq hS ρ
    exact ⟨x, funext fun i => (hx G i).trans (hρ i)⟩

end ComplementaryLemmas.RelativeCharacter
