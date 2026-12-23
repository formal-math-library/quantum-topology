import Canon.DerivedGeometry.AnimatedAlgebra
import Canon.Lemmas.InfinityCat.ContractibleSpaces
import Canon.Lemmas.InfinityCat.DiscreteCoproductCone
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.KanExtension.InitialSection
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# The ground ring is the initial animated algebra

The functor of points of the ground ring takes a polynomial algebra to the discrete space of the
maps to it from the algebra in no variables, so it is left Kan extended from that algebra, whose
value it makes a point.  As animated algebras take contractible values there, boundaries of
animated algebras starting at the ground ring fill: it is strongly initial, over every
commutative ring (Lurie, *Spectral algebraic geometry*, Remark 25.1.1.3).

## Main results

* `DerivedGeometry.bijective_sComp_constSimplex_discrete`: a set is the coproduct of its points
  among Kan complexes.
* `DerivedGeometry.animatedAlgebras.isStronglyInitial_ofAlgebra`: the theorem.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  SimplicialCategory Opposite InfinityCat

noncomputable section

namespace DerivedGeometry

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- **A set is the coproduct of its points** for the enrichment of Kan complexes in simplicial
sets. -/
theorem bijective_sComp_constSimplex_discrete {J : Type (u + 1)} {A : J → Type u} {B : Type u}
    [∀ j, Subsingleton (A j)] (a : ∀ j, A j) (f : ∀ j, A j ⟶ B)
    (hf : Function.Bijective fun j => f j (a j))
    (y : ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y)
    (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (x : (sHom (discreteKanComplex.obj B) y).obj d) j =>
      CoherentNerve.sComp (CoherentNerve.constSimplex (discreteKanComplex.map (f j)) d) x := by
  let e := Equiv.ofBijective _ hf
  refine ⟨fun x x' h => ?_, fun z => ?_⟩
  · refine Functor.functorHom_ext fun c φ => ?_
    ext v
    obtain ⟨j, rfl⟩ := hf.2 v
    exact congrArg (fun ψ : (sHom (discreteKanComplex.obj (A j)) y).obj d => ψ.app c φ (a j))
      (congrFun h j)
  · refine ⟨(show (sHom (discreteKanComplex.obj B) y).obj d from
      { app := fun c φ => ↾fun v =>
          (show (sHom (discreteKanComplex.obj (A (e.symm v))) y).obj d from z (e.symm v)).app c φ
            (a _)
        naturality := fun {c c'} g φ => by
          ext v
          exact ConcreteCategory.congr_hom
            ((show (sHom (discreteKanComplex.obj (A (e.symm v))) y).obj d from
              z (e.symm v)).naturality g φ) (a _) }), ?_⟩
    funext j
    refine Functor.functorHom_ext fun c φ => ?_
    ext p
    obtain rfl : p = a j := Subsingleton.elim (α := A j) _ _
    change (show (sHom (discreteKanComplex.obj (A (e.symm (f j (a j))))) y).obj d from
      z (e.symm (f j (a j)))).app c φ (a _) = _
    rw [show e.symm (f j (a j)) = j from e.symm_apply_apply j]
    rfl

namespace animatedAlgebras

variable (k : Type u) [CommRing k]

/-- The polynomial algebra in no variables, as an object of the index. -/
abbrev groundObject : AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ :=
  AsSmall.up.obj (op ⟨0⟩)

/-- The algebra in no variables has no endomorphism but the identity. -/
theorem subsingleton_hom_groundObject : Subsingleton (groundObject k ⟶ groundObject k) :=
  ⟨fun _ _ => ULift.ext _ _ (Quiver.Hom.unop_inj
    (MvPolynomial.algHom_ext fun i => i.elim0))⟩

/-- The objects of the index that are the algebra in no variables. -/
abbrev IsGround (a : AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) : Prop :=
  a = groundObject k

variable {k}

/-- The points of the ground ring at `b` are the maps to `b` from the algebra in no variables. -/
theorem bijective_point (b : AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) :
    Function.Bijective fun j : KanExtension.Below.{u + 1, u + 1} (IsGround k) b =>
      (PolynomialAlgebraCat.points k).map (AsSmall.down.map j.hom)
        (MvPolynomial.aeval fun _ => (0 : k)) := by
  let e : MvPolynomial (Fin 0) k ≃ₐ[k] k := MvPolynomial.isEmptyAlgEquiv k (Fin 0)
  let p : MvPolynomial (Fin 0) k →ₐ[k] k := MvPolynomial.aeval fun _ => (0 : k)
  have hp : p = e.toAlgHom := MvPolynomial.algHom_ext fun i => i.elim0
  refine ⟨?_, fun x => ?_⟩
  · rintro ⟨⟨l, hl⟩, ⟨⟨⟩⟩, g⟩ ⟨⟨l', hl'⟩, ⟨⟨⟩⟩, g'⟩ h
    subst hl hl'
    suffices g = g' by subst this; rfl
    refine ULift.ext _ _ (Quiver.Hom.unop_inj (AlgHom.ext fun z => e.injective ?_))
    have h' : p.comp g.down.unop = p.comp g'.down.unop := h
    rw [hp] at h'
    exact AlgHom.congr_fun h' z
  · let q : (AsSmall.down.obj b).unop ⟶ (⟨0⟩ : PolynomialAlgebraCat k) :=
      e.symm.toAlgHom.comp (show (AsSmall.down.obj b).unop.Ring →ₐ[k] k from x)
    let y : ObjectProperty.FullSubcategory (IsGround k) := ⟨groundObject k, rfl⟩
    refine ⟨CostructuredArrow.mk (S := ObjectProperty.ι (IsGround k)) (Y := y)
      (show (ObjectProperty.ι (IsGround k)).obj y ⟶ b from ⟨q.op⟩), ?_⟩
    change p.comp (e.symm.toAlgHom.comp _) = _
    rw [hp]
    exact AlgHom.ext fun z => e.apply_symm_apply _

/-- The functor of points of the ground ring is the colimit of its value at the algebra in no
variables over the maps from it. -/
theorem isColimitOver_cone (b : AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) :
    NerveCone.IsColimitOver (Limits.terminal.from SSet.infinityCategoryOfSpaces.{u})
      (nerveMap (KanExtension.cone.{u + 1, u + 1} (IsGround k) (ComposableArrows.mk₀ b)) ≫
        spacesOfFunctor (pointsFunctor (k := k) k)) := by
  let K := KanExtension.Below.{u + 1, u + 1} (IsGround k) b
  let G := pointsFunctor (k := k) k
  have hsub : ∀ {j j' : K} (φ ψ : j ⟶ j'), φ = ψ := by
    rintro ⟨⟨l, hl⟩, ⟨⟨⟩⟩, g⟩ ⟨⟨l', hl'⟩, ⟨⟨⟩⟩, g'⟩ φ ψ
    subst hl hl'
    exact CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
      ((subsingleton_hom_groundObject k).elim _ _))
  have : Quiver.IsThin K := fun _ _ => ⟨hsub⟩
  have hK : ∀ {j j' : K}, (j ⟶ j') → j = j' := by
    rintro ⟨⟨l, hl⟩, ⟨⟨⟩⟩, g⟩ ⟨⟨l', hl'⟩, ⟨⟨⟩⟩, g'⟩ φ
    subst hl hl'
    have w : φ.left.hom ≫ g' = g := CostructuredArrow.w φ
    rw [(subsingleton_hom_groundObject k).elim φ.left.hom (𝟙 _), Category.id_comp] at w
    subst w
    rfl
  have hb := bijective_point b
  have : Nonempty K := ⟨(hb.2 (MvPolynomial.aeval fun _ => (0 : k))).choose⟩
  have : ∀ j : K, Subsingleton
      ((PolynomialAlgebraCat.points k).obj (AsSmall.down.obj j.left.obj)) := fun j => by
    rw [show j.left.obj = groundObject k from j.left.property]
    exact ⟨fun φ ψ => MvPolynomial.algHom_ext fun i => i.elim0⟩
  refine CoherentNerve.Coproduct.isColimitOver_of_legs hK
    (n := fun j : K => G.obj (AsSmall.down.obj j.left.obj)) (n' := G.obj (AsSmall.down.obj b))
    (fun j => G.map (AsSmall.down.map j.hom)) (fun y d => ?_) fun j => ?_
  · exact bijective_sComp_constSimplex_discrete
      (A := fun j : K => (PolynomialAlgebraCat.points k).obj (AsSmall.down.obj j.left.obj))
      (fun _ => MvPolynomial.aeval fun _ => (0 : k))
      (fun j => (PolynomialAlgebraCat.points k).map (AsSmall.down.map j.hom)) hb y d
  · refine congrArg CoherentNerve.ofOrderFunctor (congrArg (CoherentNerve.down.{u} 1 ⋙ ·) ?_)
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact congrArg (fun φ => G.map (AsSmall.down.map φ)) (Category.comp_id j.hom)

/-- **The ground ring is strongly initial among animated algebras**, over every commutative
ring. -/
theorem isStronglyInitial_ofAlgebra :
    IsStronglyInitial (animatedAlgebras.ofAlgebra k : (animatedAlgebras k) _⦋0⦌) := by
  intro n σ hσ
  let Q := AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ
  let T := InfinityCat.fullSubcomplex ((ihom (opIndex (PolynomialAlgebraCat k))).obj
    SSet.infinityCategoryOfSpaces.{u}) {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)}
  let P : nerve Q ⊗ (∂Δ[n + 1] : SSet.{u + 1}) ⟶ SSet.infinityCategoryOfSpaces.{u} :=
    MonoidalClosed.uncurry (σ ≫ T.ι)
  have hat : ∀ w, lift (𝟙 (nerve Q)) (SSet.const w) ≫ P = SSet.homOfVertex (σ.app _ w).1 :=
    fun w => (SSet.homOfVertex_app (σ ≫ T.ι) w).symm
  have hh : lift (𝟙 (nerve Q)) (SSet.const (boundaryVertex n 0)) ≫ P =
      spacesOfFunctor (pointsFunctor (k := k) k) := by
    rw [hat, hσ]
    exact SSet.homOfVertex_diagramVertex_eq _
  let t : (nerve Q) _⦋0⦌ := opVertex (⟨0⟩ : PolynomialAlgebraCat k)
  let a : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ SSet.infinityCategoryOfSpaces.{u} :=
    lift (SSet.const t) (𝟙 _) ≫ P
  -- the values at the algebra in no variables are contractible, so they fill
  obtain ⟨g, hg⟩ : ∃ g, ∂Δ[n + 1].ι ≫ g = a := by
    let w := boundaryVertex.{u + 1} n (Fin.last (n + 1))
    have e : a.app _ w = (SSet.homOfVertex (σ.app _ w).1).app _ t := by
      rw [← hat]
      exact congrArg (P.app _) (Prod.ext (SSet.const_app_vertex t w)
        (SSet.const_app_vertex w t).symm)
    have hp := ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (σ.app _ w).2).1
    exact isStronglyFinal_of_contractible
      ((congrArg (fun v : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌ =>
        InfinityCat.IsHomotopyEquivalence (toUnit (v.obj ⟨⟨0⟩⟩).obj)) e).mpr hp) n a rfl
  let Z := KanExtension.chainsIn.{u + 1, u + 1} fun b : Qᵒᵖ => IsGround k b.unop
  have hz : ∀ d (z : (Z : SSet.{u + 1}).obj d),
      z.1 = (SSet.const t : (Z : SSet.{u + 1}) ⟶ nerve Q).app d z := fun d z => by
    refine CategoryTheory.Functor.ext (fun i => z.2 i) fun i j φ => ?_
    have h := subsingleton_hom_groundObject k
    exact (show Subsingleton ((z.1 : ComposableArrows Q d.unop.len).obj i ⟶
      (z.1 : ComposableArrows Q d.unop.len).obj j) by
        have hi : (z.1 : ComposableArrows Q d.unop.len).obj i = groundObject k := z.2 i
        have hj : (z.1 : ComposableArrows Q d.unop.len).obj j = groundObject k := z.2 j
        rw [hi, hj]; exact h).elim _ _
  obtain ⟨G, hG, -, -⟩ := KanExtension.exists_extension_of_isColimitOver.{u + 1, u + 1}
    (IsGround k) (q := Limits.terminal.from SSet.infinityCategoryOfSpaces.{u})
    (Limits.terminal.from _) P (snd _ _ ≫ g)
    (Limits.terminal.hom_ext _ _) (Limits.terminal.hom_ext _ _)
    (by
      ext d ⟨z, s⟩
      change P.app d (z.1, s) = g.app d s.1
      refine Eq.trans ?_ (congrArg (fun φ => φ.app d s) hg).symm
      exact congrArg (fun x => P.app d (x, s)) (hz d z))
    (fun b _ => by rw [hh]; exact isColimitOver_cone b)
  have hl : SSet.Subcomplex.range (MonoidalClosed.curry G) ≤ T :=
    range_le_fullSubcomplex _ fun v => by
      change IsProductPreservingAlgebra k _
      rw [SSet.homOfVertex_app, MonoidalClosed.uncurry_curry]
      have hv : v ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u + 1}).Subcomplex).obj (op ⦋0⦌) := fun h => by
        obtain ⟨j, hj⟩ := h 0
        obtain ⟨j', hj'⟩ := h (Fin.last (n + 1))
        rw [Subsingleton.elim (α := Fin 1) j' j, hj] at hj'
        exact Nat.succ_ne_zero n (congrArg Fin.val hj').symm
      let v' : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌ := ⟨v, hv⟩
      rw [show lift (𝟙 (nerve Q)) (SSet.const v) = lift (𝟙 _) (SSet.const v') ≫
          nerve Q ◁ ∂Δ[n + 1].ι by rw [lift_whiskerLeft, SSet.const_comp]; rfl,
        Category.assoc, hG, hat]
      exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (σ.app _ v').2
  refine ⟨SSet.Subcomplex.lift _ hl, ?_⟩
  rw [← cancel_mono T.ι]
  apply MonoidalClosed.uncurry_injective
  rw [Category.assoc, SSet.Subcomplex.lift_ι, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, hG]

end animatedAlgebras

end DerivedGeometry

end
