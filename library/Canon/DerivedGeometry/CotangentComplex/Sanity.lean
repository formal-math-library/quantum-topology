import Canon.CategoryTheory.Triangulated.FiberCofiber
import Canon.DerivedGeometry.CotangentComplex
import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.DerivedGeometry.BaseChange.SelfIntersectionSquare
import Canon.Lemmas.DerivedGeometry.Cotangent.NonzeroModule
import Canon.Lemmas.DerivedGeometry.Cotangent.RelativeCofibres
import Canon.Lemmas.DerivedGeometry.Cotangent.SumCofibres
import Canon.Lemmas.FurtherTheory.AnimatedColimits.Colimits
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.Stable.Additive.IsoEdge
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.CornerChange
import Canon.Lemmas.InfinityCat.Stable.DegenerateTriangles
import Canon.Lemmas.InfinityCat.Stable.SquareExistence
import Canon.Lemmas.RingTheory.TensorPushout
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Tests of pushouts of animated algebras and cofibre sequences along a map

* A degenerate square of animated algebras is a pushout, and from the corner of any pushout there
  is a map to the corner of every square on the same span.  Every span has a pushout, and beside one
  pushout the others on the same span are the squares equivalent to it.
* Over a non-zero ring the square that carries three copies of the ground ring to the zero ring is
  not a pushout.
* The tensor product of ordinary algebras over a flat map is a pushout; the tensor product with
  itself of a point of the line, over the functions on the line, is not.
* A base change along `g` followed by a map `v` of modules, and a map `w`, form a cofibre sequence
  along `g` exactly when `w` is the map to a cofibre of `v`, whichever base change is taken.  So
  along the identity of an algebra they are the cofibre sequences of its modules.
* Every map of pairs is the first map of a cofibre sequence along its map of algebras.
* Two modules `M` and `N` over an animated algebra have a sum `P` with a cofibre sequence
  `M ⟶ P ⟶ N`.  The free modules of ranks `m`, `m + n` and `n` form a cofibre sequence.
* The cofibre sequences along `g` are the upper and the right sides of the relative cofibre sequences
  over `g` (Lurie, *Higher algebra*, Definition 7.3.3.1).
* A base change along `g` and a map to zero form a cofibre sequence along `g`; so every pair `L` has
  the cofibre sequence `L = L ⟶ 0` along the identity of its algebra.
* Every pair `L` has the cofibre sequence `0 ⟶ L = L`, and along every map of algebras the zero
  modules form a cofibre sequence.
* The first map of a cofibre sequence along `g` lies over `g`, the second over the identity of the
  target of `g`, and on connected components the composite of the two is constant at each pair with
  no variable; so the identity of a non-zero module, twice, is not a cofibre sequence.
* The second map of a cofibre sequence that starts at a zero module is invertible.
-/

namespace DerivedGeometry.CotangentComplexSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet InfinityCat
open Cotangent (componentsMap componentsMap_comp componentsMap_congr componentsMap_id
  pairTriangle app_eq_of_subsingleton subsingleton_components_of_isZeroVertex toAlgebra_edge)

variable {k : Type u} [CommRing k]

section pushout

/-- A square of animated algebras that does not depend on one coordinate is a pushout. -/
theorem isPushout_snd (e : (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k) :
    animatedAlgebras.IsPushout (snd (Δ[1] : SSet.{u + 1}) Δ[1] ≫ e) := by
  have := animatedAlgebras.quasicategory k
  exact isPushoutSquareMap_snd e

/-- The corner of a pushout maps to the corner of every square on the same span. -/
theorem nonempty_edge_of_isPushout {q : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hq : animatedAlgebras.IsPushout q) (w : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k)
    (hw : squareSpan.ι ≫ w = squareSpan.ι ≫ q) :
    Nonempty (Edge (q.app _ (unitSquareVertex 1 1)) (w.app _ (unitSquareVertex 1 1))) := by
  have := animatedAlgebras.quasicategory k
  let v := unitSquareVertex.{u + 1} 1 1
  let π := (pre (squareSpan.{u + 1}).ι).app (animatedAlgebras k)
  have hext : IsInitialExtension squareSpan.ι q :=
    (isPushoutSquare_iff_isInitialExtension q).1 ((isPushoutSquareMap_iff q).1 hq)
  obtain ⟨σ, hσ₀, hσ₁⟩ := exists_boundary_one (X := (ihom _).obj (animatedAlgebras k))
    (homVertexEquiv _ _ q) (homVertexEquiv _ _ w)
  have hσ : σ ≫ π =
      ∂Δ[1].ι ≫ SSet.const (homVertexEquiv _ (animatedAlgebras k) (squareSpan.ι ≫ q)) := by
    symm
    refine (boundary_ι_comp_eq_iff _ _).2 fun i => ?_
    rw [yonedaEquiv_zero, comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex]
    fin_cases i
    · refine Eq.trans ?_ ((congrArg (π.app _) hσ₁).trans (pre_app_homVertexEquiv _ _)).symm
      rw [hw, SSet.yonedaEquiv_const_one]
      exact δ_comp_σ_self_apply (i := 0) _
    · refine Eq.trans ?_ ((congrArg (π.app _) hσ₀).trans (pre_app_homVertexEquiv _ _)).symm
      rw [SSet.yonedaEquiv_const_one]
      exact δ_comp_σ_succ_apply (i := 0) _
  obtain ⟨l, hl, -⟩ := hext 0 σ _ hσ hσ₀
  obtain ⟨d⟩ := (boundary_one_extension_iff (σ ≫ evalAt (animatedAlgebras k) v)).1
    ⟨l ≫ evalAt (animatedAlgebras k) v, by rw [← hl, Category.assoc]⟩
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, hσ₀, hσ₁] at d
  exact ⟨d.ofEq rfl rfl⟩

/-- **Pushouts exist**: every two maps out of an animated algebra have one. -/
theorem exists_isPushout (s : (squareSpan.{u + 1} : SSet.{u + 1}) ⟶ animatedAlgebras k) :
    ∃ q, squareSpan.ι ≫ q = s ∧ animatedAlgebras.IsPushout q := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨h, x, hs, hh⟩ := FurtherTheory.AnimatedColimits.hasColimitsOfShape k
    (fun n => inferInstance) s
  obtain ⟨q, hq, -, hq'⟩ := exists_pushoutSquare hh
  exact ⟨q, hq.trans hs, (isPushoutSquareMap_iff q).2 hq'⟩

/-- **Pushouts are unique.**  Beside one pushout, a square on an equivalent span is a pushout
exactly when it is equivalent to the first. -/
theorem isPushout_iff_areNaturallyEquivalent
    {q w : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k} (hq : animatedAlgebras.IsPushout q)
    (h : AreNaturallyEquivalent (squareSpan.ι ≫ w) (squareSpan.ι ≫ q)) :
    animatedAlgebras.IsPushout w ↔ AreNaturallyEquivalent w q := by
  have := animatedAlgebras.quasicategory k
  have hq' := (isPushoutSquareMap_iff q).1 hq
  exact (isPushoutSquareMap_iff w).trans
    ⟨fun hw => areNaturallyEquivalent_of_isPushoutSquare hw hq' h, fun e => e.isPushoutSquare hq'⟩

/-- An ordinary algebra, as a vertex of animated algebras through the embedding. -/
noncomputable def algebraVertex (R : CommAlgCat.{u} k) : (animatedAlgebras k) _⦋0⦌ :=
  (animatedAlgebras.ofAlgebraFunctor k).app _ (ComposableArrows.mk₀ R)

/-- Its components are its points. -/
noncomputable def componentsVertexIso (R : CommAlgCat.{u} k) :
    animatedAlgebras.components (algebraVertex R) ≅ PolynomialAlgebraCat.points (k := k) R :=
  eqToIso (congrArg componentsOfVertex
    ((SSet.diagramVertex_homOfVertex_eq _).symm.trans (congrArg SSet.diagramVertex
      ((homOfVertex_curry _ _).trans (algebraPointsMap_const k R))))) ≪≫
    componentsDiscreteIso (PolynomialAlgebraCat.points R)

/-- The map on components of a map of animated algebras. -/
noncomputable def componentsAlgebraMap {A B : (animatedAlgebras k) _⦋0⦌} (e : Edge A B) :
    animatedAlgebras.components A ⟶ animatedAlgebras.components B :=
  nerve.homEquiv (e.map (animatedAlgebras.ι k ≫ componentsPresheaves _))

/-- No map of presheaves goes from the points of the zero ring to those of a non-zero ring. -/
theorem isEmpty_points_zeroRing (Z R : Type u) [CommRing Z] [Algebra k Z] [Subsingleton Z]
    [CommRing R] [Algebra k R] [Nontrivial R] :
    IsEmpty ((PolynomialAlgebraCat.points Z : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) ⟶
      PolynomialAlgebraCat.points R) := by
  refine ⟨fun η => ?_⟩
  let f : k → ((⟨1⟩ : PolynomialAlgebraCat k) ⟶ ⟨0⟩) :=
    fun c => MvPolynomial.aeval fun _ => MvPolynomial.C c
  let p : (⟨0⟩ : PolynomialAlgebraCat k).Ring →ₐ[k] Z := MvPolynomial.aeval fun i => i.elim0
  let r : (⟨0⟩ : PolynomialAlgebraCat k).Ring →ₐ[k] R := η.app (op ⟨0⟩) p
  have hf : ∀ c, η.app (op ⟨1⟩) (p.comp (f c)) = r.comp (f c) :=
    fun c => NatTrans.naturality_apply η (f c).op p
  have hp : p.comp (f 0) = p.comp (f 1) := AlgHom.ext fun _ => Subsingleton.elim _ _
  have h : r.comp (f 0) = r.comp (f 1) :=
    (hf 0).symm.trans ((congrArg (η.app (op ⟨1⟩)) hp).trans (hf 1))
  have h' := AlgHom.congr_fun h (MvPolynomial.X (0 : Fin 1))
  simp [f] at h'

/-- There is no map of animated algebras from the zero ring to a non-zero ring. -/
theorem isEmpty_edge_zeroRing (Z R : CommAlgCat.{u} k) [Subsingleton Z] [Nontrivial R] :
    IsEmpty (Edge (algebraVertex Z) (algebraVertex R)) :=
  ⟨fun e => (isEmpty_points_zeroRing (k := k) Z R).false
    ((componentsVertexIso Z).inv ≫ componentsAlgebraMap e ≫ (componentsVertexIso R).hom)⟩

/-- The map from the ground ring to the zero ring. -/
noncomputable def toZeroRing (k : Type u) [CommRing k] : (animatedAlgebras k) _⦋1⦌ :=
  (animatedAlgebras.ofAlgebraFunctor k).app _
    (ComposableArrows.mk₁ (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (⊤ : Ideal k))))

theorem toZeroRing_δ :
    (animatedAlgebras k).δ 1 (toZeroRing k) = algebraVertex (CommAlgCat.of k k) ∧
      (animatedAlgebras k).δ 0 (toZeroRing k) =
        algebraVertex (CommAlgCat.of k (k ⧸ (⊤ : Ideal k))) :=
  ⟨(δ_naturality_apply _ _ _).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)),
    (δ_naturality_apply _ _ _).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))⟩

/-- The square with three copies of the ground ring and the zero ring at the last corner. -/
noncomputable def collapsedSquare (k : Type u) [CommRing k] :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k :=
  mapOfPair ⟨fun a => min a.1 a.2, fun _ _ h => min_le_min h.1 h.2⟩ ≫
    SSet.yonedaEquiv.symm (toZeroRing k)

theorem collapsedSquare_span :
    squareSpan.ι ≫ SSet.const (algebraVertex (CommAlgCat.of k k)) =
      squareSpan.ι ≫ collapsedSquare k := by
  have h : squareSpan.ι ≫ mapOfPair ⟨fun a => min a.1 a.2, fun _ _ h => min_le_min h.1 h.2⟩ =
      SSet.const (stdSimplex.obj₀Equiv.{u + 1}.symm (0 : Fin 2)) := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine SSet.stdSimplex.ext _ _ fun l => ?_
    rcases x.2 with hx | hx
    · exact (congrArg₂ min (hx l) rfl).trans (min_eq_left (Fin.zero_le _))
    · exact (congrArg₂ min rfl (hx l)).trans (min_eq_right (Fin.zero_le _))
  rw [SSet.comp_const, collapsedSquare, ← Category.assoc, h, SSet.const_comp,
    SSet.yonedaEquiv_symm_app_vertex_zero, toZeroRing_δ.1]

theorem collapsedSquare_corner :
    (collapsedSquare k).app _ (unitSquareVertex 1 1) =
      algebraVertex (CommAlgCat.of k (k ⧸ (⊤ : Ideal k))) := by
  rw [← toZeroRing_δ.2, ← SSet.yonedaEquiv_symm_app_vertex_one]
  refine congrArg ((SSet.yonedaEquiv.symm (toZeroRing k)).app (op ⦋0⦌)) ?_
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  obtain rfl := Subsingleton.elim (α := Fin 1) l 0
  rfl

/-- Over a non-zero ring the collapsed square is not a pushout. -/
theorem not_isPushout_collapsedSquare [Nontrivial k] :
    ¬ animatedAlgebras.IsPushout (collapsedSquare k) := by
  intro h
  obtain ⟨e⟩ := nonempty_edge_of_isPushout h _ collapsedSquare_span
  have hc : ∀ {X Y : SSet.{u + 1}} (y : Y _⦋0⦌) (x : X _⦋0⦌),
      (SSet.const y : X ⟶ Y).app _ x = y := fun {X Y} y x => by
    change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
      Functor.map_id_apply]
  exact (isEmpty_edge_zeroRing _ _).false (e.ofEq collapsedSquare_corner (hc _ _))

end pushout

section tensor

open TensorProduct CoherentNerve FoundationalLemmas.SigmaInfinity

attribute [local instance 2000] Preorder.smallCategory

variable (k) (B A C : Type u) [CommRing B] [CommRing A] [CommRing C] [Algebra k B] [Algebra k A]
  [Algebra k C] [Algebra B A] [Algebra B C] [IsScalarTower k B A] [IsScalarTower k B C]

/-- The square of the tensor product of two ordinary algebras `A` and `C` over `B`. -/
noncomputable abbrev tensorSquare : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k :=
  squareNerveMap (squareOfMaps (CommAlgCat.ofHom (IsScalarTower.toAlgHom k B A))
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k B C))
    (CommAlgCat.ofHom ((Algebra.TensorProduct.includeLeft : A →ₐ[B] A ⊗[B] C).restrictScalars k))
    (CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight : C →ₐ[B] A ⊗[B] C).restrictScalars k))
    (CommAlgCat.isPushout_tensorProduct k B A C).w.symm) ≫ animatedAlgebras.ofAlgebraFunctor k

/-- When `A` is flat over `B`, the square of the tensor product of `A` and `C` over `B` is a
pushout. -/
theorem isPushout_tensorSquare [Algebra ℚ k] [Module.Flat B A] :
    animatedAlgebras.IsPushout (tensorSquare k B A C) :=
  isPushout_of_flat (CommAlgCat.isPushout_tensorProduct k B A C)
    (RingHom.flat_algebraMap_iff.2 inferInstance)

end tensor

open Polynomial in
/-- The square of the tensor product with itself of a point of the line is not a pushout: the
pushout has a homotopy group in degree one. -/
theorem not_isPushout_tensorSquare (k : Type u) [Field k] [Algebra ℚ k] (c : k) :
    ¬ animatedAlgebras.IsPushout
      (tensorSquare k k[X] (k[X] ⧸ Ideal.span {X - C c}) (k[X] ⧸ Ideal.span {X - C c})) :=
  not_isPushout_of_point (quotientSpanXSubCAlgEquiv c)

section cofibre

/-- Two factorisations of one map of pairs through coCartesian maps, the second of them over a
degenerate triangle of algebras, differ by a coCartesian map of modules. -/
private theorem exists_comparison {B : (animatedAlgebras k) _⦋0⦌} {g : (animatedAlgebras k) _⦋1⦌}
    {τ τ' : (animatedModules k) _⦋2⦌}
    (hc : IsCoCartesianEdge (animatedModules.toAlgebra k) ((animatedModules k).δ 2 τ))
    (hc' : IsCoCartesianEdge (animatedModules.toAlgebra k) ((animatedModules k).δ 2 τ'))
    (hp : (animatedModules k).δ 1 τ' = (animatedModules k).δ 1 τ)
    (hτ' : (animatedModules.toAlgebra k).app _ τ' = (animatedAlgebras k).σ 1 g)
    {M M' L : (modulesOver B) _⦋0⦌} (v : Edge M L) (v' : Edge M' L)
    (hv : v.edge.1 = (animatedModules k).δ 0 τ) (hv' : v'.edge.1 = (animatedModules k).δ 0 τ') :
    ∃ T : (modulesOver B : SSet.{u + 1}) _⦋2⦌,
      IsCoCartesianEdge (animatedModules.toAlgebra k) ((modulesOver B : SSet.{u + 1}).δ 2 T).1 ∧
        (modulesOver B : SSet.{u + 1}).δ 0 T = v'.edge ∧
        (modulesOver B : SSet.{u + 1}).δ 1 T = v.edge := by
  have := animatedAlgebras.quasicategory k
  have := Cotangent.innerFibration_toAlgebra (k := k)
  have hg : (animatedModules.toAlgebra k).app _ ((animatedModules k).δ 2 τ') = g :=
    ((δ_naturality_apply _ _ _).trans (congrArg _ hτ')).trans (δ_comp_σ_succ_apply (i := 1) g)
  have ha₁ : (animatedAlgebras k).δ 1 ((animatedModules.toAlgebra k).app (op ⦋2⦌) τ) = g := by
    refine (δ_naturality_apply (animatedModules.toAlgebra k) 1 τ).symm.trans ?_
    rw [← hp, δ_naturality_apply, hτ']
    exact δ_comp_σ_self_apply (i := 1) g
  have ha₀ : (animatedAlgebras k).δ 0 ((animatedModules.toAlgebra k).app (op ⦋2⦌) τ) =
      (animatedAlgebras k).σ 0 B := by
    refine (δ_naturality_apply (animatedModules.toAlgebra k) 0 τ).symm.trans ?_
    rw [← hv]
    exact toAlgebra_edge v
  obtain ⟨s, hs₂, hs₁, hs⟩ := hc.exists_two_simplex ((animatedModules k).δ 2 τ')
    ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl τ').trans ((congrArg _ hp).trans
      (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl τ).symm))
    ((animatedModules.toAlgebra k).app (op ⦋2⦌) τ)
    (δ_naturality_apply (animatedModules.toAlgebra k) 2 τ).symm (ha₁.trans hg.symm)
  obtain ⟨ρ, hρ₁, hρ₂, hρ₃, hρ⟩ := hc.exists_three_simplex τ' τ s hs₂ hs₂.symm hs₁.symm hp
    ((animatedAlgebras k).σ 2 ((animatedModules.toAlgebra k).app (op ⦋2⦌) τ))
    (by
      rw [hτ']
      exact (δ_comp_σ_of_le_apply (i := (1 : Fin 3)) (j := (1 : Fin 2)) le_rfl _).trans
        (congrArg _ ha₁))
    (δ_comp_σ_self_apply (i := 2) _)
    ((δ_comp_σ_succ_apply (i := 2) _).trans hs.symm)
  obtain ⟨T, hT⟩ : ∃ T : (modulesOver B : SSet.{u + 1}) _⦋2⦌,
      T.1 = (animatedModules k).δ 0 ρ := by
    refine ⟨⟨_, (Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨SimplexCategory.σ 1 ≫ SimplexCategory.σ 0, ?_⟩⟩, rfl⟩
    rw [δ_naturality_apply, hρ, op_comp, Functor.map_comp_apply]
    exact ((δ_comp_σ_of_le_apply (i := (0 : Fin 3)) (j := (1 : Fin 2)) (Fin.zero_le _) _).trans
      (congrArg _ ha₀)).symm
  have h₂ : ((modulesOver B : SSet.{u + 1}).δ 2 T).1 = (animatedModules k).δ 0 s :=
    (congrArg ((animatedModules k).δ 2) hT).trans
      ((δ_comp_δ_apply (i := (0 : Fin 3)) (j := 2) (by decide) ρ).symm.trans (congrArg _ hρ₃))
  have h₁ : (modulesOver B : SSet.{u + 1}).δ 1 T = v.edge := Subtype.ext
    ((congrArg ((animatedModules k).δ 1) hT).trans
      ((δ_comp_δ_apply (i := (0 : Fin 3)) (j := 1) (by decide) ρ).symm.trans
        ((congrArg _ hρ₂).trans hv.symm)))
  have h₀ : (modulesOver B : SSet.{u + 1}).δ 0 T = v'.edge := Subtype.ext
    ((congrArg ((animatedModules k).δ 0) hT).trans
      ((δ_comp_δ_self_apply (i := (0 : Fin 3)) ρ).trans ((congrArg _ hρ₁).trans hv'.symm)))
  exact ⟨T, h₂.symm ▸ IsCoCartesianEdge.second_of_triangle Cotangent.innerFibration_toAlgebra s
    (hs₂.symm ▸ hc) (hs₁.symm ▸ hc'), h₀, h₁⟩

/-- **After base change along `g` the cofibre sequences along `g` are those of modules.**  When `p₁`
is any base change along `g` followed by a map `v` of modules over the target of `g`, the second
map is one to a cofibre of `v`.  So the choice of the base change does not matter. -/
theorem isCofibreSequenceAlong_iff_cofiber {g : (animatedAlgebras k) _⦋1⦌}
    {τ : (animatedModules k) _⦋2⦌}
    (hτ : (animatedModules.toAlgebra k).app _ τ = (animatedAlgebras k).σ 1 g)
    (hc : IsCoCartesianEdge (animatedModules.toAlgebra k) ((animatedModules k).δ 2 τ))
    {M L' L'' : (modulesOver ((animatedAlgebras k).δ 0 g)) _⦋0⦌} (v : Edge M L') (w : Edge L' L'')
    (hv : v.edge.1 = (animatedModules k).δ 0 τ) :
    animatedModules.IsCofibreSequenceAlong g ((animatedModules k).δ 1 τ) w.edge.1 ↔
      ∃ F : v.Cofiber, F.π.edge = w.edge := by
  let B := (animatedAlgebras k).δ 0 g
  have := animatedAlgebras.quasicategory k
  have := Cotangent.innerFibration_toAlgebra (k := k)
  have := Cotangent.quasicategory_modulesOver B
  constructor
  · rintro ⟨τ', -, hc', hp₁, M', L₁, Z, L₂, v', w', z, z', d, τ₁, τ₂, hv', hw, hZ, hpo⟩
    have hwe : w'.edge = w.edge := Subtype.ext hw
    obtain rfl : L₁ = L' := by rw [← w'.src_eq, hwe, w.src_eq]
    obtain rfl : L₂ = L'' := by rw [← w'.tgt_eq, hwe, w.tgt_eq]
    obtain rfl := Edge.ext hwe
    -- the comparison of the two base changes, and its inverse
    obtain ⟨T', hT', h₀', h₁'⟩ := exists_comparison hc' hc hp₁.symm hτ v' v hv' hv
    have hd : (animatedModules k).δ 2 ((animatedModules k).σ 0 v'.edge.1) =
        (animatedModules k).σ 0 M'.1 :=
      (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
        (congrArg _ (congrArg Subtype.val v'.src_eq))
    obtain ⟨T, hT, h₀, h₁⟩ := exists_comparison (g := (animatedAlgebras k).σ 0 B) (τ := T'.1)
      (τ' := (animatedModules k).σ 0 v'.edge.1) hT'
      (hd.symm ▸ isCoCartesianEdge_σ Cotangent.innerFibration_toAlgebra M'.1)
      ((δ_comp_σ_succ_apply (i := 0) v'.edge.1).trans (congrArg Subtype.val h₁').symm)
      (by
        rw [σ_naturality_apply, toAlgebra_edge v']
        exact σ_comp_σ_apply (i := 0) (j := 0) le_rfl _)
      v v' (congrArg Subtype.val h₀').symm (δ_comp_σ_self_apply (i := 0) _).symm
    let e : Edge M M' := Edge.mk ((modulesOver B : SSet.{u + 1}).δ 2 T)
      (by rw [← v.src_eq, ← h₁]; exact δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl T)
      (by
        rw [← v'.src_eq, ← h₀]
        exact δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) T)
    obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre e hT
    obtain ⟨f, f', d', σ₁, σ₂, h⟩ := exists_isPushoutSquare_of_invStruct I
      (Edge.CompStruct.mk T rfl h₀ h₁) hpo
    exact ⟨⟨L₂, Z, w', f, f', d', σ₁, σ₂, hZ, h⟩, rfl⟩
  · rintro ⟨F, hF⟩
    exact ⟨τ, hτ, hc, rfl, M, L', F.zero, F.obj, v, F.π, F.toZero, F.fromZero, F.diag, F.τ₁, F.τ₂,
      hv, congrArg Subtype.val hF, F.isCofiberSequence⟩

/-- **Along the identity of an algebra the cofibre sequences are those of its modules.** -/
theorem isCofibreSequenceAlong_id_iff {B : (animatedAlgebras k) _⦋0⦌}
    {L L' L'' : (modulesOver B) _⦋0⦌} (v : Edge L L') (w : Edge L' L'') :
    animatedModules.IsCofibreSequenceAlong ((animatedAlgebras k).σ 0 B) v.edge.1 w.edge.1 ↔
      ∃ F : v.Cofiber, F.π.edge = w.edge := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨g, hg⟩ : ∃ g, (animatedAlgebras k).σ 0 B = g := ⟨_, rfl⟩
  obtain rfl : (animatedAlgebras k).δ 0 g = B := hg ▸ δ_comp_σ_self_apply (i := 0) B
  have h₂ : (animatedModules k).δ 2 ((animatedModules k).σ 0 v.edge.1) =
      (animatedModules k).σ 0 L.1 :=
    (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
      (congrArg _ (congrArg Subtype.val v.src_eq))
  have h := isCofibreSequenceAlong_iff_cofiber (g := g) (τ := (animatedModules k).σ 0 v.edge.1)
    (by
      rw [σ_naturality_apply, toAlgebra_edge v]
      exact (σ_comp_σ_apply (i := 0) (j := 0) le_rfl _).trans (congrArg _ hg))
    (h₂ ▸ isCoCartesianEdge_σ Cotangent.innerFibration_toAlgebra L.1) v w
    (δ_comp_σ_self_apply (i := 0) _).symm
  rw [hg]
  rwa [show (animatedModules k).δ 1 ((animatedModules k).σ 0 v.edge.1) = v.edge.1 from
    δ_comp_σ_succ_apply (i := 0) _] at h

/-- **Every map of pairs is the first map of a cofibre sequence** along its map of algebras. -/
theorem exists_isCofibreSequenceAlong (p₁ : (animatedModules k) _⦋1⦌) :
    ∃ p₂, animatedModules.IsCofibreSequenceAlong
      ((animatedModules.toAlgebra k).app _ p₁) p₁ p₂ := by
  have := animatedAlgebras.quasicategory k
  have := Cotangent.innerFibration_toAlgebra (k := k)
  obtain ⟨g, hg⟩ : ∃ g, (animatedModules.toAlgebra k).app _ p₁ = g := ⟨_, rfl⟩
  obtain ⟨c, hc, hcg, hc₁⟩ := Cotangent.exists_baseChange g (m := (animatedModules k).δ 1 p₁)
    ((δ_naturality_apply _ _ _).trans (congrArg _ hg))
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hc.exists_two_simplex p₁ hc₁.symm ((animatedAlgebras k).σ 1 g)
    ((δ_comp_σ_succ_apply (i := 1) g).trans hcg.symm)
    ((δ_comp_σ_self_apply (i := 1) g).trans hg.symm)
  let B := (animatedAlgebras k).δ 0 g
  obtain ⟨v, hv⟩ : ∃ v : (modulesOver B : SSet.{u + 1}) _⦋1⦌, v.1 = (animatedModules k).δ 0 τ := by
    refine ⟨⟨_, (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, ?_⟩⟩, rfl⟩
    rw [δ_naturality_apply, hτ]
    exact (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl g).symm
  obtain ⟨F⟩ := Cotangent.nonempty_cofiber (Edge.mk v rfl rfl)
  refine ⟨F.π.edge.1, ?_⟩
  rw [hg, ← hτ₁]
  exact (isCofibreSequenceAlong_iff_cofiber hτ (hτ₂ ▸ hc) (Edge.mk v rfl rfl) F.π hv).2 ⟨F, rfl⟩

/-- **Sums**: two modules `M` and `N` over an animated algebra have a sum `P` with a cofibre sequence
`M ⟶ P ⟶ N`, whose second map has a section. -/
theorem exists_isCofibreSequenceAlong_sum {B : (animatedAlgebras k) _⦋0⦌}
    (M N : (modulesOver B) _⦋0⦌) :
    ∃ (P : (modulesOver B) _⦋0⦌) (i : Edge M P) (j : Edge N P) (w : Edge P N),
      animatedModules.IsCofibreSequenceAlong ((animatedAlgebras k).σ 0 B) i.edge.1 w.edge.1 ∧
        Nonempty (Edge.CompStruct j w (.id N)) := by
  obtain ⟨P, i, j, w, F, hF, h⟩ := Cotangent.exists_cofiber_sum M N
  exact ⟨P, i, j, w, (isCofibreSequenceAlong_id_iff i w).2 ⟨F, hF⟩, h⟩

/-- **Free modules**: over every animated algebra `B` there is a cofibre sequence
`B ^ m ⟶ B ^ (m + n) ⟶ B ^ n`. -/
theorem exists_isCofibreSequenceAlong_free (B : (animatedAlgebras k) _⦋0⦌) (m n : ℕ) :
    ∃ (v : Edge (animatedModules.free m B) (animatedModules.free (m + n) B))
      (w : Edge (animatedModules.free (m + n) B) (animatedModules.free n B)),
      animatedModules.IsCofibreSequenceAlong ((animatedAlgebras k).σ 0 B) v.edge w.edge := by
  obtain ⟨v, w, h⟩ := Cotangent.exists_cofiber_free B m n
  exact ⟨Cotangent.pairEdge v, Cotangent.pairEdge w, (isCofibreSequenceAlong_id_iff v w).2 h⟩

/-- The first map of a cofibre sequence along `g` lies over `g`. -/
theorem toAlgebra_fst {g : (animatedAlgebras k) _⦋1⦌} {p₁ p₂ : (animatedModules k) _⦋1⦌}
    (h : animatedModules.IsCofibreSequenceAlong g p₁ p₂) :
    (animatedModules.toAlgebra k).app _ p₁ = g := by
  obtain ⟨τ, hτ, -, rfl, -⟩ := h
  exact ((δ_naturality_apply _ _ _).trans (congrArg _ hτ)).trans (δ_comp_σ_self_apply (i := 1) g)

/-- The first module of a cofibre sequence along `g` is one over the source of `g`. -/
theorem toAlgebra_source {g : (animatedAlgebras k) _⦋1⦌} {p₁ p₂ : (animatedModules k) _⦋1⦌}
    (h : animatedModules.IsCofibreSequenceAlong g p₁ p₂) :
    (animatedModules.toAlgebra k).app _ ((animatedModules k).δ 1 p₁) =
      (animatedAlgebras k).δ 1 g :=
  (δ_naturality_apply _ _ _).trans (congrArg _ (toAlgebra_fst h))

/-- **The cofibre sequences along `g` are the relative cofibre sequences over `g`** (Lurie, *Higher
algebra*, Definition 7.3.3.1): the upper and the right side of a pushout square of pairs whose
vertical sides are maps of modules and whose lower left corner is a zero module. -/
theorem isCofibreSequenceAlong_iff_isRelativeCofiberSequence {g : (animatedAlgebras k) _⦋1⦌}
    {p₁ p₂ : (animatedModules k) _⦋1⦌} :
    animatedModules.IsCofibreSequenceAlong g p₁ p₂ ↔
      ∃ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedModules k,
        IsRelativeCofiberSequence (animatedModules.toAlgebra k) z ∧
        z ≫ animatedModules.toAlgebra k = fst _ _ ≫ SSet.yonedaEquiv.symm g ∧
        z.app _ (unitSquareEdge 0 0 1 0).edge = p₁ ∧
        z.app _ (unitSquareEdge 1 0 1 1).edge = p₂ := by
  constructor
  · intro h
    obtain rfl := toAlgebra_fst h
    exact Cotangent.exists_isRelativeCofiberSequence h
  · rintro ⟨z, hz, hg, rfl, rfl⟩
    exact Cotangent.isCofibreSequenceAlong_of_isRelativeCofiberSequence hz hg

/-- A pair over the target of a degenerate edge at its algebra. -/
noncomputable def overDegenerate (X : (animatedModules k) _⦋0⦌) :
    (modulesOver ((animatedAlgebras k).δ 0 ((animatedAlgebras k).σ 0
      ((animatedModules.toAlgebra k).app _ X)))) _⦋0⦌ :=
  ⟨X, (vertex_mem_fibre_iff _ _ _).2 (δ_comp_σ_self_apply (i := 0) _).symm⟩

/-- A coCartesian map over `g`, that is a base change along `g`, followed by a map to a zero module
is a cofibre sequence along `g`. -/
theorem isCofibreSequenceAlong_of_isCoCartesianEdge {g : (animatedAlgebras k) _⦋1⦌}
    {c : (animatedModules k) _⦋1⦌} (hc : IsCoCartesianEdge (animatedModules.toAlgebra k) c)
    (hg : (animatedModules.toAlgebra k).app _ c = g)
    {L W : (modulesOver ((animatedAlgebras k).δ 0 g)) _⦋0⦌} (hL : (animatedModules k).δ 0 c = L.1)
    (hW : IsZeroVertex (modulesOver ((animatedAlgebras k).δ 0 g) : SSet.{u + 1}) W)
    (e : Edge L W) : animatedModules.IsCofibreSequenceAlong g c e.edge.1 := by
  have := Cotangent.quasicategory_modulesOver ((animatedAlgebras k).δ 0 g)
  have h₂ : (animatedModules k).δ 2 ((animatedModules k).σ 1 c) = c :=
    δ_comp_σ_succ_apply (i := 1) c
  refine ⟨(animatedModules k).σ 1 c, (σ_naturality_apply _ _ _).trans (congrArg _ hg),
    h₂.symm ▸ hc, δ_comp_σ_self_apply (i := 1) c, L, L, W, W, .id L, e, e, .id W, e, .compId e,
    .idComp e, ?_, rfl, hW, isPushoutSquare_compId_idComp e⟩
  exact ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl c).trans
    (congrArg _ hL)).symm

/-- Every pair has the cofibre sequence of its identity and a map to the zero module. -/
theorem exists_isCofibreSequenceAlong_id (X : (animatedModules k) _⦋0⦌) :
    ∃ p₂, animatedModules.IsCofibreSequenceAlong
      ((animatedAlgebras k).σ 0 ((animatedModules.toAlgebra k).app _ X))
      ((animatedModules k).σ 0 X) p₂ := by
  have := animatedAlgebras.quasicategory k
  have := Cotangent.quasicategory_modulesOver ((animatedAlgebras k).δ 0
    ((animatedAlgebras k).σ 0 ((animatedModules.toAlgebra k).app _ X)))
  obtain ⟨e⟩ := ((isStronglyFinal_iff_isHomTerminal _).2
    (Cotangent.isZeroVertex_zeroObject _).2).nonempty_edge (overDegenerate X)
  exact ⟨_, isCofibreSequenceAlong_of_isCoCartesianEdge (L := overDegenerate X)
    (isCoCartesianEdge_σ Cotangent.innerFibration_toAlgebra X) (σ_naturality_apply _ _ _)
    (δ_comp_σ_self_apply (i := 0) X) (Cotangent.isZeroVertex_zeroObject _) e⟩

/-- Every pair `L` has the cofibre sequence `0 ⟶ L = L` along the identity of its algebra. -/
theorem exists_isCofibreSequenceAlong_zero (X : (animatedModules k) _⦋0⦌) :
    ∃ p₁, animatedModules.IsCofibreSequenceAlong
      ((animatedAlgebras k).σ 0 ((animatedModules.toAlgebra k).app _ X))
      p₁ ((animatedModules k).σ 0 X) := by
  have := animatedAlgebras.quasicategory k
  let B := (animatedAlgebras k).δ 0
    ((animatedAlgebras k).σ 0 ((animatedModules.toAlgebra k).app _ X))
  have := Cotangent.quasicategory_modulesOver B
  let Z := Cotangent.zeroObject B
  obtain ⟨e⟩ := (Cotangent.isStronglyInitial_zeroObject B).nonempty_edge (overDegenerate X)
  have h₂ : (animatedModules k).δ 2 ((animatedModules k).σ 0 e.edge.1) =
      (animatedModules k).σ 0 Z.1 :=
    (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
      (congrArg _ (congrArg Subtype.val e.src_eq))
  refine ⟨e.edge.1, (animatedModules k).σ 0 e.edge.1, ?_,
    h₂.symm ▸ isCoCartesianEdge_σ Cotangent.innerFibration_toAlgebra _,
    δ_comp_σ_succ_apply (i := 0) _, _, _, _, _, e, .id _, .id _, e, e, .idComp e, .compId e,
    (δ_comp_σ_self_apply (i := 0) _).symm, rfl, Cotangent.isZeroVertex_zeroObject B,
    isPushoutSquare_idComp_compId e⟩
  rw [σ_naturality_apply, toAlgebra_edge e]
  exact (σ_comp_σ_apply (i := 0) (j := 0) le_rfl _).trans
    (congrArg (fun x => (animatedAlgebras k).σ 1 ((animatedAlgebras k).σ 0 x))
      (δ_comp_σ_self_apply (i := 0) _))

/-- Along every map of algebras the zero modules form a cofibre sequence. -/
theorem isCofibreSequenceAlong_zeroSection (g : (animatedAlgebras k) _⦋1⦌) :
    animatedModules.IsCofibreSequenceAlong g ((Cotangent.zeroSection k).app _ g)
      ((animatedModules k).σ 0 (Cotangent.zeroObject ((animatedAlgebras k).δ 0 g)).1) := by
  refine isCofibreSequenceAlong_of_isCoCartesianEdge (Cotangent.isCoCartesianEdge_zeroSection g) ?_
    (δ_naturality_apply (Cotangent.zeroSection k) 0 g).symm (Cotangent.isZeroVertex_zeroObject _)
    (.id (Cotangent.zeroObject ((animatedAlgebras k).δ 0 g)))
  rw [← NatTrans.comp_app_apply, Cotangent.zeroSection_toAlgebra]
  rfl

/-- The second map of a cofibre sequence along `g` is one of modules over the target of `g`. -/
theorem toAlgebra_snd {g : (animatedAlgebras k) _⦋1⦌} {p₁ p₂ : (animatedModules k) _⦋1⦌}
    (h : animatedModules.IsCofibreSequenceAlong g p₁ p₂) :
    (animatedModules.toAlgebra k).app _ p₂ =
      (animatedAlgebras k).σ 0 ((animatedAlgebras k).δ 0 g) := by
  obtain ⟨τ, -, -, -, M, L', Z, L'', v, w, z, z', d, τ₁, τ₂, -, rfl, -⟩ := h
  exact toAlgebra_edge w

/-- On components at a pair with no variable the composite of a cofibre sequence is constant. -/
theorem componentsMap_composite {g : (animatedAlgebras k) _⦋1⦌}
    {X Y W : (animatedModules k) _⦋0⦌} {e₁ : Edge X Y} {e₂ : Edge Y W}
    (h : animatedModules.IsCofibreSequenceAlong g e₁.edge e₂.edge) (n : ℕ)
    (x y : (animatedModules.components X).obj (op (⟨⟨0⟩, n⟩ : PolynomialModuleCat k))) :
    (componentsMap e₁ ≫ componentsMap e₂).app _ x =
      (componentsMap e₁ ≫ componentsMap e₂).app _ y := by
  obtain ⟨τ, -, -, hp₁, M, L', Z, L'', v, w, z, z', d, τ₁, τ₂, hv, hw, hZ, -⟩ := h
  let B := (animatedAlgebras k).δ 0 g
  have := Cotangent.quasicategory_modulesOver B
  -- the ends of the two maps
  have hY : L'.1 = Y := by
    rw [← e₂.src_eq, ← hw]
    exact (congrArg Subtype.val w.src_eq).symm
  have hW : L''.1 = W := by
    rw [← e₂.tgt_eq, ← hw]
    exact (congrArg Subtype.val w.tgt_eq).symm
  subst hY hW
  let c : Edge X M.1 := Edge.mk ((animatedModules k).δ 2 τ)
    (by
      rw [← e₁.src_eq, ← hp₁]
      exact δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) τ).trans
      ((congrArg ((animatedModules k).δ 1) hv.symm).trans (congrArg Subtype.val v.src_eq)))
  let t : Edge.CompStruct c (Cotangent.pairEdge v) e₁ := Edge.CompStruct.mk τ rfl hv.symm hp₁
  rw [← componentsMap_comp t,
    componentsMap_congr (show e₂.edge = (Cotangent.pairEdge w).edge from hw.symm),
    Category.assoc, componentsMap_comp (pairTriangle τ₂), ← componentsMap_comp (pairTriangle τ₁)]
  have := subsingleton_components_of_isZeroVertex hZ n
  rw [← Category.assoc]
  exact app_eq_of_subsingleton _ _ _ x y

/-- The identity of a non-zero module, twice, is not a cofibre sequence. -/
theorem not_isCofibreSequenceAlong_id (A M : Type u) [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module A M] [Nontrivial M] (g : (animatedAlgebras k) _⦋1⦌) :
    ¬ animatedModules.IsCofibreSequenceAlong g
      (Edge.id (animatedModules.ofModule (k := k) A M)).edge
      (Edge.id (animatedModules.ofModule (k := k) A M)).edge := by
  intro h
  obtain ⟨x, y, hxy⟩ := Cotangent.nontrivial_components_ofModule (k := k) A M
  have e := componentsMap_composite h 1 x y
  rw [componentsMap_id, Category.id_comp] at e
  exact hxy e

/-- A coCartesian map out of a zero module ends at a zero module. -/
theorem isZeroVertex_of_isCoCartesianEdge {g : (animatedAlgebras k) _⦋1⦌}
    {c : (animatedModules k) _⦋1⦌} (hc : IsCoCartesianEdge (animatedModules.toAlgebra k) c)
    (hg : (animatedModules.toAlgebra k).app _ c = g)
    (h₁ : (animatedModules k).δ 1 c = (Cotangent.zeroObject ((animatedAlgebras k).δ 1 g)).1)
    {M : (modulesOver ((animatedAlgebras k).δ 0 g)) _⦋0⦌} (h₀ : (animatedModules k).δ 0 c = M.1) :
    IsZeroVertex (modulesOver ((animatedAlgebras k).δ 0 g) : SSet.{u + 1}) M := by
  have := animatedAlgebras.quasicategory k
  have := Cotangent.innerFibration_toAlgebra (k := k)
  let B := (animatedAlgebras k).δ 0 g
  have := Cotangent.quasicategory_modulesOver B
  let s := (Cotangent.zeroSection k).app _ g
  have hs : (animatedModules.toAlgebra k).app _ s = g := by
    rw [← NatTrans.comp_app_apply, Cotangent.zeroSection_toAlgebra]
    rfl
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hc.exists_two_simplex s
    ((δ_naturality_apply (Cotangent.zeroSection k) 1 g).symm.trans h₁.symm)
    ((animatedAlgebras k).σ 1 g) ((δ_comp_σ_succ_apply (i := 1) g).trans hg.symm)
    ((δ_comp_σ_self_apply (i := 1) g).trans hs.symm)
  let e : Edge M (Cotangent.zeroObject B) := Edge.mk ⟨(animatedModules k).δ 0 σ,
      (Subcomplex.mem_ofSimplex_obj_iff B _).2 ⟨SimplexCategory.σ 0, ?_⟩⟩
    (Subtype.ext ?_) (Subtype.ext ?_)
  · obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre e
      (IsCoCartesianEdge.second_of_triangle Cotangent.innerFibration_toAlgebra σ (hσ₂.symm ▸ hc)
        (hσ₁.symm ▸ Cotangent.isCoCartesianEdge_zeroSection g))
    have := isIso_homMk_of_invStruct I
    exact isZeroVertex_of_iso (asIso (Truncated.HomotopyCategory.homMk e.toTruncated)).symm
      (Cotangent.isZeroVertex_zeroObject B)
  · refine Eq.trans ?_ (δ_naturality_apply (animatedModules.toAlgebra k) 0 σ).symm
    rw [hσ]
    exact (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl g).symm
  · refine Eq.trans ?_ h₀
    rw [← hσ₂]
    exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm
  · refine Eq.trans ?_ (δ_naturality_apply (Cotangent.zeroSection k) 0 g).symm
    change _ = (animatedModules k).δ 0 s
    rw [← hσ₁]
    exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) (Fin.zero_le _) σ).symm

/-- The second map of a cofibre sequence that starts at a zero module is invertible. -/
theorem nonempty_invStruct_of_source_zero {g : (animatedAlgebras k) _⦋1⦌}
    {Y W : (modulesOver ((animatedAlgebras k).δ 0 g)) _⦋0⦌}
    {e₁ : Edge (Cotangent.zeroObject ((animatedAlgebras k).δ 1 g)).1 Y.1} {e₂ : Edge Y W}
    (h : animatedModules.IsCofibreSequenceAlong g e₁.edge e₂.edge.1) :
    Nonempty e₂.InvStruct := by
  obtain ⟨τ, hτ, hc, hp₁, M, L', Z, L'', v, w, z, z', d, τ₁, τ₂, hv, hw, hZ, hpo⟩ := h
  have hg := ((δ_naturality_apply _ _ _).trans (congrArg _ hτ)).trans
    (δ_comp_σ_succ_apply (i := 1) g)
  have := Cotangent.quasicategory_modulesOver ((animatedAlgebras k).δ 0 g)
  have hwe : w.edge = e₂.edge := Subtype.ext hw
  obtain rfl : L' = Y := by rw [← w.src_eq, hwe, e₂.src_eq]
  obtain rfl : L'' = W := by rw [← w.tgt_eq, hwe, e₂.tgt_eq]
  obtain rfl := Edge.ext hwe
  have hM : IsZeroVertex (modulesOver ((animatedAlgebras k).δ 0 g) : SSet.{u + 1}) M := by
    refine isZeroVertex_of_isCoCartesianEdge hc hg ?_ ?_
    · rw [← e₁.src_eq, ← hp₁]
      exact δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl τ
    · rw [← v.src_eq]
      exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) τ).trans
        (congrArg ((animatedModules k).δ 1) hv.symm)
  obtain ⟨q, h₁, h₂⟩ := exists_square_map τ₁ τ₂
  obtain ⟨-, hz, hiff⟩ := NerveSquare.isPushoutSquare_congr
    (τ₁ := (unitSquareTriangle 0 1).map q) (τ₂ := (unitSquareTriangle 1 0).map q) h₁ h₂
  have h₀₀ : q.app _ (unitSquareVertex 0 0) = M := by
    rw [← v.src_eq, ← τ₂.d₂, ← h₂]
    exact ((unitSquareEdge 0 0 1 0).map q).src_eq.symm.trans
      (congrArg _ ((unitSquareTriangle 1 0).map q).d₂.symm)
  have hiso : IsIso (Truncated.HomotopyCategory.homMk
      ((unitSquareEdge 0 0 1 0).map (squareTransposition ≫ q)).toTruncated) :=
    Limits.IsZero.isIso (isZero_hoObj (h₀₀.symm ▸ hM)) (isZero_hoObj (hz.symm ▸ hZ)) _
  obtain ⟨I⟩ := nonempty_invStruct_of_isIso_homMk _ (isIso_homMk_bottom (squareTransposition ≫ q)
    (isPushoutSquare_transposition q (hiff.2 hpo)) hiso)
  refine ⟨I.ofEq ?_⟩
  rw [← τ₂.d₀, ← h₂]
  exact ((unitSquareTriangle 1 0).map q).d₀.symm

end cofibre

end DerivedGeometry.CotangentComplexSanity
