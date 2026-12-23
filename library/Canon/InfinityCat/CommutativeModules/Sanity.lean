import Canon.InfinityCat.CommutativeModules
import Canon.InfinityCat.OperadAlgebra.Sanity
import Canon.InfinityCat.SemiInert.Sanity
import Canon.Lemmas.FurtherTheory.InfinityCat.JoinModulesFibration
import Canon.Lemmas.FurtherTheory.InfinityCat.RegularEndomorphisms
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CommutativeModules.RegularNerve
import Canon.Lemmas.InfinityCat.CommutativeModules.RegularUnit
import Canon.Lemmas.InfinityCat.ConstantSectionAlgebras
import Canon.Lemmas.InfinityCat.UnitVertexObject

/-!
# Tests for modules over commutative algebra objects

The forgetful map lies over `N(Fin_*)`.  The value of a module at a null map is the value of its
algebra at the target; the regular module of `A` lives over `A` and `⟨1⟩` and has the value of `A`
at `⟨1⟩` as underlying object.  For the commutative operad itself a module is determined by its
chain of pointed sets, while the trivial operad has no modules, as it has no commutative algebra
objects.

The modules over one algebra `A` are the fibre product of all modules with the point `A`.  Over
`⟨0⟩` they form a point, and inert maps act on them.  If all modules form a coCartesian fibration
they are a symmetric monoidal infinity-category, and in a symmetric monoidal category the regular
module is the tensor product of no modules.  Over a commutative algebra in the rational vector
spaces the maps from the regular module to itself are the linear maps.

For a partial order with finite joins as tensor product every algebra is an element `x`, and the
modules over it are the elements above `x`, each determined by its underlying object; the
regular module is `x`, their unit object.  An edge of modules is coCartesian over algebras and
pointed sets exactly when its target is the least possible.
-/

namespace InfinityCat

namespace CommutativeModulesSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open FoundationalLemmas.TensorPresentable

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- The underlying object of a module lies over its pointed set. -/
theorem forget_comp : commutativeModules.forget q ≫ q = commutativeModules.toFinPointed q := by
  ext n x
  exact congrArg (fun φ => φ.app n (commutativeModules.diagonalPoint x))
    (CommutativeModuleSimplex.map_proj (q := q) x)

/-- The point of a module at a semi-inert map out of its pointed set. -/
def pointAt {k n : ℕ} (x : CommutativeModuleSimplex q ⦋0⦌)
    (hx : x.chain = SSet.const (NFin.pt n)) (f : FinPtd.of.{u} n ⟶ FinPtd.of k)
    (hf : FinPtd.IsSemiInert f) :
    (matchedPairs x.chain semiInertArrows.source : SSet.{u}) _⦋0⦌ :=
  ⟨(stdSimplex.obj₀Equiv.symm 0, SemiInertSanity.vertexOf f hf), by
    change x.chain.app _ _ = _
    rw [hx]
    exact ComposableArrows.ext₀ rfl⟩

/-- The points at which a module over `⟨n⟩` has values are the semi-inert maps out of `⟨n⟩`. -/
theorem exists_eq_pointAt {n : ℕ} (x : CommutativeModuleSimplex q ⦋0⦌)
    (hx : x.chain = SSet.const (NFin.pt n))
    (p : (matchedPairs x.chain semiInertArrows.source : SSet.{u}) _⦋0⦌) :
    ∃ (k : ℕ) (f : FinPtd.of.{u} n ⟶ FinPtd.of k) (hf : FinPtd.IsSemiInert f),
      p = pointAt x hx f hf := by
  obtain ⟨⟨v, s⟩, hp⟩ := p
  obtain ⟨⟨⟨⟨a⟩, ⟨b⟩, f⟩, hf⟩, rfl⟩ := ComposableArrows.mk₀_surjective s
  change x.chain.app _ v = _ at hp
  rw [hx] at hp
  obtain rfl : n = a :=
    congrArg (fun z : ComposableArrows FinPtd.{u} 0 => z.left.card) hp
  exact ⟨b, f, hf, Subtype.ext (Prod.ext
    (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)) rfl)⟩

/-- At a null map the value of a module is the value of its algebra at the target. -/
theorem map_pointAt_null {k n : ℕ} (x : CommutativeModuleSimplex q ⦋0⦌)
    (hx : x.chain = SSet.const (NFin.pt n)) (f : FinPtd.of.{u} n ⟶ FinPtd.of k)
    (hf : FinPtd.IsNull f) (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)
    (hA : x.algebra = SSet.const A) :
    x.map.app _ (pointAt x hx f hf.isSemiInert) = (algebraSection q A).app _ (NFin.pt k) := by
  rw [x.map_null _ _ ((SemiInertSanity.vertexOf_mem_null_iff f hf.isSemiInert).2 hf)]
  have e : lift (const A) (𝟙 NFin.{u}) ≫ algebraEval q = algebraSection q A := rfl
  rw [← e, hA]
  rfl

/-- A module over a family of points has, from its value at the identity to its value at each
`ρ^i`, a coCartesian edge: its underlying family determines its value at each point. -/
theorem exists_isCoCartesianEdge_rho {n : ℕ} (x : CommutativeModuleSimplex q ⦋0⦌)
    (hx : x.chain = SSet.const (NFin.pt n)) (i : Fin n) :
    ∃ e : C _⦋1⦌, IsCoCartesianEdge q e ∧
      C.δ 1 e = x.map.app _ (pointAt x hx (𝟙 _) (FinPtd.isSemiInert_id _)) ∧
      C.δ 0 e = x.map.app _ (pointAt x hx (FinPtd.rho.{u} n i)
        (SemiInertSanity.isSemiInert_rho n i)) := by
  let v : (stdSimplex.{u}.obj ⦋0⦌) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let g : FinPtd.SemiInertArrow.mk (𝟙 (FinPtd.of.{u} n)) (FinPtd.isSemiInert_id _) ⟶
      FinPtd.SemiInertArrow.mk (FinPtd.rho.{u} n i) (SemiInertSanity.isSemiInert_rho n i) :=
    ObjectProperty.homMk (Arrow.homMk (𝟙 _) (FinPtd.rho.{u} n i) rfl)
  let p : (matchedPairs x.chain semiInertArrows.source : SSet.{u}) _⦋1⦌ :=
    ⟨((stdSimplex.{u}.obj ⦋0⦌).σ 0 v, ComposableArrows.mk₁ g), by
      change x.chain.app _ _ = _
      rw [hx]
      exact ComposableArrows.ext₁ rfl rfl (by simp [semiInertArrows.source, g]; rfl)⟩
  refine ⟨x.map.app _ p, x.map_inert v p rfl fun j => ?_, ?_, ?_⟩
  · exact ⟨i, (if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _)), fun y hy => by
      by_contra hne
      exact nomatch hy.symm.trans (if_neg hne)⟩
  · rw [← δ_naturality_apply]
    exact congrArg (x.map.app _) (Subtype.ext (Prod.ext
      (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
      (ComposableArrows.ext₀ rfl)))
  · rw [← δ_naturality_apply]
    exact congrArg (x.map.app _) (Subtype.ext (Prod.ext
      (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
      (ComposableArrows.ext₀ rfl)))

/-- A commutative algebra object, as a map, is a section that is a map of operads. -/
theorem algebraSection_comp (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌) :
    algebraSection q A ≫ q = 𝟙 NFin.{u} :=
  (isOperadMap_algebraSection q A).1

variable (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)

/-- The regular module of `A` lives over `A`. -/
theorem toAlgebras_regularModule :
    (commutativeModules.toAlgebras q).app _ (regularModule q A).1.1 = A :=
  yonedaEquiv_const A

/-- The regular module lives over `⟨1⟩`. -/
theorem proj_regularModule :
    (commutativeModulesOver.proj q A).app _ (regularModule q A).1 = NFin.pt 1 :=
  yonedaEquiv_const _

/-- The underlying object of the regular module is the underlying object of `A`. -/
theorem forget_regularModule :
    (commutativeModules.forget q).app _ (regularModule q A).1.1 =
      (algebraSection q A).app _ (NFin.pt 1) :=
  congrArg ((algebraSection q A).app _)
    (ComposableArrows.ext₀ (congrArg (fun s : ComposableArrows FinPtd.{u} 0 => s.obj 0)
      (yonedaEquiv_const (NFin.pt.{u} 1))))

/-- At a semi-inert map `⟨1⟩ ⟶ ⟨k⟩` the value of the regular module is the value of `A` at
`⟨k⟩`, so `A` acts on itself by its multiplication. -/
theorem map_regularModule {k : ℕ} (f : FinPtd.of.{u} 1 ⟶ FinPtd.of k)
    (hf : FinPtd.IsSemiInert f) (hx : (regularModule q A).1.1.chain = SSet.const (NFin.pt 1)) :
    (regularModule q A).1.1.map.app _ (pointAt (regularModule q A).1.1 hx f hf) =
      (algebraSection q A).app _ (NFin.pt k) :=
  congrArg ((algebraSection q A).app _) (ComposableArrows.ext₀ rfl)

/-- The algebra `A` in the modules over `A` is a section of the projection to `N(Fin_*)`. -/
theorem regularAlgebra_comp_proj :
    regularAlgebra q A ≫ commutativeModulesOver.proj q A = 𝟙 NFin.{u} := by
  ext n σ
  exact Equiv.apply_symm_apply _ σ

/-- Its object over `⟨1⟩` is the regular module. -/
theorem regularAlgebra_pt_one :
    (regularAlgebra q A).app _ (NFin.pt 1) = (regularModule q A).1 := by
  refine Subtype.ext ?_
  change regularAlgebraSimplex q A _ = regularAlgebraSimplex q A _
  exact congrArg (regularAlgebraSimplex q A)
    ((Equiv.symm_apply_eq _).2 (yonedaEquiv_const _).symm)

/-- The underlying algebra of `A` in the modules over `A` is `A`. -/
theorem regularAlgebra_comp_forget :
    regularAlgebra q A ≫ (commutativeModulesOver q A).ι ≫ commutativeModules.forget q =
      algebraSection q A := by
  ext n σ
  refine congrArg ((algebraSection q A).app n) ?_
  change semiInertArrows.target.app n (semiInertArrows.diagonal.app n _) = σ
  rw [← NatTrans.comp_app_apply, SemiInertSanity.diagonal_comp_source_target.2,
    NatTrans.id_app, ConcreteCategory.id_apply]

/-- Over an inner fibration the section sends inert maps to coCartesian edges: it is an algebra
in the modules over `A`. -/
theorem isOperadMap_regularAlgebra [InnerFibration q] :
    IsOperadMap (𝟙 NFin.{u}) (commutativeModulesOver.proj q A) (regularAlgebra q A) := by
  refine ⟨regularAlgebra_comp_proj A, fun e he => ?_⟩
  have hp : (commutativeModulesOver.proj q A).app _ ((regularAlgebra q A).app _ e) = e :=
    Equiv.apply_symm_apply _ e
  refine ⟨hp.symm ▸ he.1, IsCoCartesianEdge.of_isPullback
    (commutativeModulesOver.isPullback_proj q A)
    (commutativeModules.isCoCartesianEdge_proj_of_inert _ ?_ fun s h hT => ?_)⟩
  · exact hp.symm ▸ he.1
  · obtain ⟨T, hT⟩ := hT
    have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
    change IsCoCartesianEdge q ((algebraSection q A).app _ (semiInertArrows.target.app _ s))
    rw [hT, show (algebraSection q A).app _ (NFin.{u}.σ 0 T) =
      C.σ 0 ((algebraSection q A).app _ T) from NatTrans.naturality_apply _ _ _]
    exact isCoCartesianEdge_of_isInvertibleEdge ‹_› (Edge.id _)
      ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

/-- Over an inner fibration, so over a fibration of operads, `A` in the modules over `A` is an
object of the infinity-category of commutative algebras in `Mod_A(C)`, and the regular module is
its value at `⟨1⟩`. -/
theorem exists_algebra_value_regularModule [InnerFibration q] :
    ∃ R : (operadAlgebras (𝟙 NFin.{u}) (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌,
      algebraSection (commutativeModulesOver.proj q A) R ≫
          (commutativeModulesOver q A).ι ≫ commutativeModules.forget q = algebraSection q A ∧
        (algebraSection (commutativeModulesOver.proj q A) R).app _ (NFin.pt 1) =
          (regularModule q A).1 := by
  refine ⟨⟨homVertexEquiv NFin.{u} (commutativeModulesOver q A : SSet.{u}) (regularAlgebra q A),
    (homVertexEquiv_mem_operadAlgebras_iff _ _ _).2
      (isOperadMap_regularAlgebra A)⟩, ?_, ?_⟩
  · simp only [algebraSection, Equiv.symm_apply_apply]
    exact regularAlgebra_comp_forget A
  · simp only [algebraSection, Equiv.symm_apply_apply]
    exact regularAlgebra_pt_one A

/-- The underlying family of a family of modules over `A` lies over the same pointed set. -/
theorem ι_comp_forget_comp : (commutativeModulesOver q A).ι ≫ commutativeModules.forget q ≫ q =
    commutativeModulesOver.proj q A :=
  congrArg ((commutativeModulesOver q A).ι ≫ ·) forget_comp

/-- The modules over `A` are the fibre product of all modules and the point `A`, over the pairs of
an algebra and a pointed finite set. -/
theorem isPullback_over : IsPullback (commutativeModulesOver q A).ι
    (commutativeModulesOver.proj q A) (commutativeModules.proj q)
    (lift (SSet.const A) (𝟙 NFin.{u})) :=
  commutativeModulesOver.isPullback_proj q A

/-- Over `⟨0⟩` the modules over `A` form a point: there is one empty family of modules, and its
maps to itself are trivial. -/
theorem nonempty_unique_fibre_zero (d : SimplexCategoryᵒᵖ) :
    Nonempty (Unique
      ((fibre (commutativeModulesOver.proj q A) (NFin.pt.{u} 0) : SSet.{u}).obj d)) := by
  have := commutativeModulesOver.subsingleton_fibre_zero q A d
  exact ⟨uniqueOfSubsingleton ((fibre (commutativeModulesOver.proj q A) (NFin.pt.{u} 0) :
    SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op ⟨(regularAlgebra q A).app _ (NFin.pt 0),
      (vertex_mem_fibre_iff _ _ _).2
        (congrArg (fun φ => φ.app _ (NFin.pt 0)) (regularAlgebra_comp_proj A))⟩)⟩

/-- Over an inner fibration the modules over `A` have coCartesian lifts of inert maps, given by a
functor between the fibres. -/
theorem exists_isAssociatedFunctor_of_isInert [InnerFibration q] {n m : ℕ}
    {f : FinPtd.of.{u} n ⟶ FinPtd.of m} (hf : FinPtd.IsInert f) :
    ∃ F, IsAssociatedFunctor (commutativeModulesOver.proj q A)
      (show Edge (NFin.pt.{u} n) (NFin.pt m) from nerve.edgeMk f) F :=
  let ⟨F, hF, _⟩ := commutativeModulesOver.exists_isAssociatedFunctor_of_isInert hf
  ⟨F, hF⟩

/-- If the projection from modules to algebras and pointed finite sets is a coCartesian fibration,
the modules over `A` form a symmetric monoidal infinity-category. -/
theorem isSymmetricMonoidal_over [IsSymmetricMonoidal q]
    (hq : IsCoCartesianFibration (commutativeModules.proj q)) :
    IsSymmetricMonoidal (commutativeModulesOver.proj q A) :=
  commutativeModulesOver.isSymmetricMonoidal_proj q A hq

/-- In a symmetric monoidal category the regular module is the tensor product of no modules. -/
theorem isUnitVertex_regularModule {D : Type u} [Category.{0} D] {q : nerve D ⟶ NFin.{u}}
    (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌) :
    IsUnitVertex (commutativeModulesOver.proj q A) (regularModule q A).1 :=
  ⟨(regularAlgebra q A).app _ (NFin.fold 0).edge,
    ConcreteCategory.congr_hom (NatTrans.congr_app (regularAlgebra_comp_proj A) _) _,
    isCoCartesianEdge_regularAlgebra q A _,
    ((NFin.fold 0).map (regularAlgebra q A)).tgt_eq.trans (regularAlgebra_pt_one A)⟩

/-- In the commutative operad a module is determined by its chain of pointed finite sets. -/
theorem toFinPointed_app_injective (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((commutativeModules.toFinPointed (𝟙 NFin.{u})).app n) := by
  intro x y h
  have hc : CommutativeModuleSimplex.chain (q := 𝟙 NFin.{u}) x = y.chain := yonedaEquiv.injective h
  refine CommutativeModuleSimplex.ext hc ?_ fun Δ p p' hp => ?_
  · apply (cancel_mono (operadAlgebras (𝟙 NFin.{u}) (𝟙 NFin.{u})).ι).1
    ext Δ s
    have hpt : ∀ a b : (operadAlgebras (𝟙 NFin.{u}) (𝟙 NFin.{u}) : SSet.{u}).obj Δ, a.1 = b.1 :=
      fun a b => by
        have ha := a.2.1
        have hb := b.2.1
        rw [(ihom NFin.{u}).map_id] at ha hb
        obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 ha
        obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hb
        obtain rfl : φ = ψ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun i => Subsingleton.elim (α := Fin 1) _ _))
        exact hφ.symm.trans hψ
    exact hpt _ _
  · have hx := congrArg (fun φ => φ.app Δ p) (CommutativeModuleSimplex.map_proj (q := 𝟙 _) x)
    have hy := congrArg (fun φ => φ.app Δ p') (CommutativeModuleSimplex.map_proj (q := 𝟙 _) y)
    exact hx.trans ((congrArg (fun t => semiInertArrows.target.app Δ t.2) hp).trans hy.symm)

/-- In the commutative operad every chain of pointed sets carries a module: for vertices, the
composite of the target map with the identity. -/
theorem exists_module_id (n : ℕ) :
    ∃ x : (commutativeModules (𝟙 NFin.{u})) _⦋0⦌,
      (commutativeModules.toFinPointed (𝟙 NFin.{u})).app _ x = NFin.pt n := by
  let A : (operadAlgebras (𝟙 NFin.{u}) (𝟙 NFin.{u}) : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv _ _ (𝟙 NFin.{u}),
      (vertex_mem_operadAlgebras_comm_iff _ _).2 rfl⟩
  refine ⟨
    { chain := SSet.const (NFin.pt n)
      algebra := SSet.const A
      map := (matchedPairs _ semiInertArrows.source).ι ≫ snd _ _ ≫ semiInertArrows.target
      map_proj := Category.comp_id _
      map_null := fun Δ p _ => rfl
      map_inert := fun _ _ _ _ => isCoCartesianEdge_id _ }, yonedaEquiv_const _⟩

/-- The trivial operad has no modules over commutative algebras: it has no such algebras. -/
theorem isEmpty_commutativeModules_triv :
    IsEmpty ((commutativeModules (NFin.arrows fun _ _ f => FinPtd.IsInert.{u} f).ι) _⦋0⦌) :=
  ⟨fun x => by
    have h := ((commutativeModules.toAlgebras _).app _ x).2
    exact (Set.ext_iff.1 operadAlgebras_comm_triv_obj_zero _).1 h⟩

/-! ### Commutative algebras over the rational numbers -/

/-- Over a commutative algebra `R` in the rational vector spaces a linear map from `R` to itself is
a map of modules exactly when it is `R`-linear. -/
theorem exists_edge_regularModule_iff {R : Type} [CommRing R] [Algebra ℚ R] (φ : R →ₗ[ℚ] R) :
    (∃ e : Edge (regularModule RatVect.proj (FurtherTheory.RationalAlgebra.algebra R))
        (regularModule RatVect.proj (FurtherTheory.RationalAlgebra.algebra R)),
      (commutativeModules.forget RatVect.proj).app _ e.edge.1.1 =
        ComposableArrows.mk₁ (RatVect.single.map (ModuleCat.ofHom φ))) ↔
      ∀ x y, φ (x * y) = φ x * y :=
  FurtherTheory.RationalAlgebra.exists_edge_regularModule_iff φ

/-! ### Partial orders with finite joins -/

section Join

variable {L : Type u} [SemilatticeSup L] [OrderBot L]

/-- In a partial order with finite joins there is a module over the algebra of `x` with
underlying object `y` exactly when `x ≤ y`. -/
theorem exists_module_iff (x y : L) :
    (∃ M : (underlying (commutativeModulesOver.proj (JoinFam.proj L) (ModFam.algebraOf x)) :
        SSet.{u}) _⦋0⦌,
      (commutativeModules.forget (JoinFam.proj L)).app _ M.1.1 =
        ComposableArrows.mk₀ (⟨1, fun _ => y⟩ : JoinFam L)) ↔ x ≤ y := by
  constructor
  · rintro ⟨M, hM⟩
    have h := congrArg (fun z : ComposableArrows (JoinFam L) 0 =>
      ChainFactorization.JoinFam.memOr z.left ⊥ 0) ((ModFam.forget_module M).symm.trans hM)
    have e : ∀ l : L, ChainFactorization.JoinFam.memOr (⟨1, fun _ => l⟩ : JoinFam L) ⊥ 0 = l :=
      fun _ => dif_pos Nat.one_pos
    have h' : ModFam.moduleValue M = y := (e _).symm.trans (h.trans (e y))
    exact le_of_eq_of_le (ModFam.algebraValue_algebraOf x).symm
      (le_of_le_of_eq (ModFam.le_moduleValue M) h')
  · intro h
    refine ⟨ModFam.moduleAt _ y (le_of_eq_of_le (ModFam.algebraValue_algebraOf x) h), ?_⟩
    rw [ModFam.forget_module, ModFam.moduleValue_moduleAt]

/-- Among the truth values with their joins, `true` is a module over the algebra of `false`: its
values over null maps are those of the algebra, and no square joins them to its own value by an
inert map. -/
theorem exists_module_true :
    ∃ M : (underlying (commutativeModulesOver.proj (JoinFam.proj Bool)
        (JoinFam.constAlgebra false)) : SSet.{0}) _⦋0⦌,
      (commutativeModules.forget (JoinFam.proj Bool)).app _ M.1.1 =
        ComposableArrows.mk₀ (⟨1, fun _ => true⟩ : JoinFam Bool) := by
  have h : ModFam.algebraValue (JoinFam.constAlgebra (false : Bool)) = false := by
    rw [ModFam.algebraValue, algebraSection, JoinFam.symm_constAlgebra]
    exact dif_pos Nat.one_pos
  rw [ModFam.eq_algebraOf (JoinFam.constAlgebra false), h]
  exact (exists_module_iff false true).2 (Bool.false_le _)

variable {A : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌}

/-- In a partial order with finite joins a module is determined by its underlying object. -/
theorem eq_of_forget_eq
    (M N : (underlying (commutativeModulesOver.proj (JoinFam.proj L) A) : SSet.{u}) _⦋0⦌)
    (h : (commutativeModules.forget (JoinFam.proj L)).app _ M.1.1 =
      (commutativeModules.forget (JoinFam.proj L)).app _ N.1.1) : M = N := by
  have h' := congrArg (fun z : ComposableArrows (JoinFam L) 0 =>
    ChainFactorization.JoinFam.memOr z.left ⊥ 0)
    (((ModFam.forget_module M).symm.trans h).trans (ModFam.forget_module N))
  have e : ∀ l : L, ChainFactorization.JoinFam.memOr (⟨1, fun _ => l⟩ : JoinFam L) ⊥ 0 = l :=
    fun _ => dif_pos Nat.one_pos
  exact ModFam.moduleValue_injective ((e _).symm.trans (h'.trans (e _)))

/-- The regular module of the algebra of `x` is `x`, the least of the modules. -/
theorem moduleValue_regularModule :
    ModFam.moduleValue (regularModule (JoinFam.proj L) A) = ModFam.algebraValue A := by
  have h : (commutativeModules.forget (JoinFam.proj L)).app _
      (regularModule (JoinFam.proj L) A).1.1 =
        ComposableArrows.mk₀ (⟨1, fun _ => ModFam.algebraValue A⟩ : JoinFam L) := by
    rw [forget_regularModule, ModFam.algebraSection_eq]
    exact ComposableArrows.ext₀ rfl
  have h' := congrArg (fun z : ComposableArrows (JoinFam L) 0 =>
    ChainFactorization.JoinFam.memOr z.left ⊥ 0) ((ModFam.forget_module _).symm.trans h)
  have e : ∀ l : L, ChainFactorization.JoinFam.memOr (⟨1, fun _ => l⟩ : JoinFam L) ⊥ 0 = l :=
    fun _ => dif_pos Nat.one_pos
  exact (e _).symm.trans (h'.trans (e _))

/-- `Mod(C)^⊗` for a partial order with finite joins is the nerve of the category of elements
with finite families of elements above them, over the same pointed sets. -/
theorem exists_iso_nerve_modFam :
    ∃ e : nerve (ModFam L) ≅ commutativeModules (JoinFam.proj L),
      e.hom ≫ commutativeModules.toFinPointed (JoinFam.proj L) = nerveMap (ModFam.index L) ∧
        e.hom ≫ commutativeModules.forget (JoinFam.proj L) = nerveMap (ModFam.family L) :=
  ⟨ModFam.modulesIso L, ModFam.toModules_toFinPointed, ModFam.toModules_forget⟩

/-- An edge of modules is coCartesian over algebras and pointed sets exactly when each member of
its target is at most the join of the target algebra and the members sent to it. -/
theorem isCoCartesianEdge_proj_iff {M N : ModFam L} (g : M ⟶ N) :
    IsCoCartesianEdge (commutativeModules.proj (JoinFam.proj L))
        ((ModFam.toModules L).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) ↔
      ∀ b, N.fam.mem b ≤ N.base ⊔ JoinFam.push g.1.1 M.fam.mem b :=
  ⟨ModFam.le_of_isCoCartesianEdge_proj g, ModFam.isCoCartesianEdge_proj g⟩

/-- In a partial order with finite joins the modules over an element form a symmetric monoidal
infinity-category with the element as unit object. -/
theorem exists_isUnitObject_regularModule :
    ∃ h : IsSymmetricMonoidal (commutativeModulesOver.proj (JoinFam.proj L) A),
      SymmetricMonoidalInfinityCategory.IsUnitObject ⟨_, _, h⟩ (regularModule (JoinFam.proj L) A) :=
  have := JoinFam.isSymmetricMonoidal_proj (L := L)
  have h := isSymmetricMonoidal_over A FurtherTheory.isCoCartesianFibration_modules_join
  ⟨h, (isUnitVertex_regularModule A).isUnitObject h⟩

end Join

end CommutativeModulesSanity

end InfinityCat
