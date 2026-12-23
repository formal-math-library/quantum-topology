import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.DerivedGeometry.QCoh
import Canon.Lemmas.DerivedGeometry.SmoothPointsInitial
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct

/-!
# An affine with two isomorphic identity points

The product of the points of `Spec A` with the contractible space on two labels is a prestack
with two identity points, joined by invertible edges.  Both are smooth.

## Main definitions

* `DerivedGeometry.Prestack.doubledSpec R`: the prestack, for a dg algebra `R`.
* `DerivedGeometry.Prestack.doubledPoint R b`, `DerivedGeometry.Prestack.doubledLabel`: its points
  and the labels of the affines smooth over it.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The points of `Spec R`, each twice. -/
def doubledSpec : Prestack k :=
  let A := (toAnimated k).app (op ⦋0⦌) (algebraVertex R)
  ⟨Over.mk (fst (Spec A).points (nerve (Codiscrete (ULift.{u + 1} Bool))) ≫ (Spec A).proj),
    (SSet.leftHornInclusions.{u + 1}).rlp.comp_mem _ _ (by
      rintro _ _ _ ⟨i, hi⟩
      refine ⟨fun {f g} sq => ?_⟩
      have := HigherCat.kanComplex_nerve_codiscrete (ULift.{u + 1} Bool)
      obtain ⟨d, hd⟩ := SSet.KanComplex.hornFilling (f ≫ snd _ _)
      refine ⟨⟨{ l := lift g d
                 fac_left := ?_
                 fac_right := lift_fst _ _ }⟩⟩
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst]
        exact sq.w.symm
      · rw [Category.assoc, lift_snd, hd]) (Spec A).property⟩

/-- The points form a quasicategory. -/
theorem quasicategory_doubledSpec : Quasicategory (doubledSpec R).points := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (Spec ((toAnimated k).app (op ⦋0⦌) (algebraVertex R))).points :=
    inferInstanceAs (Quasicategory (altSlice (SSet.const ((toAnimated k).app (op ⦋0⦌)
      (algebraVertex R)) : Δ[0] ⟶ animatedAlgebras k)))
  exact quasicategory_prod_nerve_codiscrete _

/-- The two identity points. -/
def doubledPoint (b : Bool) : (dgPoints (doubledSpec R) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨((Spec.identityPoint ((toAnimated k).app _ (algebraVertex R)),
      nerveEquiv.symm (Codiscrete.mk ⟨b⟩)), algebraVertex R),
    Spec.proj_identityPoint ((toAnimated k).app _ (algebraVertex R))⟩

/-- Both are initial. -/
theorem isHomInitial_doubledPoint (b : Bool) :
    IsHomInitial (doubledSpec R).points (doubledPoint R b).1.1 := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_doubledSpec R
  refine InfinityCat.IsStronglyInitial.isHomInitial fun n σ hσ => ?_
  obtain ⟨τ, hτ⟩ := HomInitial.isStronglyInitial_identity
    ((toAnimated k).app _ (algebraVertex R)) n (σ ≫ fst _ _) (congrArg Prod.fst hσ)
  let c : Fin (n + 2) → Codiscrete (ULift.{u + 1} Bool) := fun j =>
    nerveEquiv ((σ ≫ snd _ _).app _ (boundaryVertex n j))
  let τ' : Δ[n + 1] ⟶ nerve (Codiscrete (ULift.{u + 1} Bool)) :=
    yonedaEquiv.symm ({ obj := c, map := fun _ => (),
                        map_id := fun _ => rfl,
                        map_comp := fun _ _ => rfl } : Fin (n + 2) ⥤ _)
  refine ⟨lift τ τ', CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans hτ)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans ?_)
    refine hom_ext_nerve_codiscrete fun v => ?_
    obtain ⟨j, rfl⟩ : ∃ j, boundaryVertex n j = v :=
      ⟨stdSimplex.obj₀Equiv v.1, Subtype.ext (stdSimplex.obj₀Equiv.symm_apply_apply v.1)⟩
    apply nerveEquiv.injective
    rfl

/-- Both are affines smooth over the prestack. -/
theorem doubledPoint_mem (b : Bool) :
    doubledPoint R b ∈ (smoothPoints (doubledSpec R)).obj (op ⦋0⦌) :=
  have := animatedAlgebras.quasicategory k
  have := quasicategory_doubledSpec R
  mem_smoothPoints_of_isSmoothPoint
    (isSmoothPoint_of_isHomInitial _ (isHomInitial_doubledPoint R b))

/-- The vertices of the two. -/
def doubledVertex (b : Bool) : (smoothPoints (doubledSpec R) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨doubledPoint R b, doubledPoint_mem R b⟩

/-- The label of an affine smooth over the prestack. -/
def doubledLabel (y : (smoothPoints (doubledSpec R) : SSet.{u + 1}) _⦋0⦌) : Bool :=
  (nerveEquiv (show (nerve (Codiscrete (ULift.{u + 1} Bool))) _⦋0⦌ from y.1.1.1.2)).as.down

theorem doubledLabel_doubledVertex (b : Bool) : doubledLabel R (doubledVertex R b) = b :=
  rfl

/-- An identity of the algebra is an edge between any two of them. -/
theorem exists_edge_doubledVertex (b b' : Bool) :
    ∃ e : SSet.Edge (doubledVertex R b) (doubledVertex R b'),
      (algebraEdge (𝟙 R.1)).edge =
        (smoothPoints.algebra (doubledSpec R)).app _ e.edge := by
  let S := (Spec ((toAnimated k).app (op ⦋0⦌) (algebraVertex R)))
  let x := Spec.identityPoint ((toAnimated k).app (op ⦋0⦌) (algebraVertex R))
  let s : (dgPoints (doubledSpec R) : SSet.{u + 1}) _⦋1⦌ :=
    ⟨((S.points.σ 0 x, ComposableArrows.mk₁ (X₀ := Codiscrete.mk (ULift.up.{u + 1} b))
        (X₁ := Codiscrete.mk (ULift.up.{u + 1} b')) ()), (DGAlgebra k).σ 0 (algebraVertex R)), by
      change S.proj.app _ (S.points.σ 0 x) = (toAnimated k).app _ ((DGAlgebra k).σ 0 _)
      rw [SSet.σ_naturality_apply S.proj, SSet.σ_naturality_apply (toAnimated k)]
      exact congrArg _ (Spec.proj_identityPoint _)⟩
  have h₁ : (dgPoints (doubledSpec R) : SSet.{u + 1}).δ 1 s = doubledPoint R b :=
    Subtype.ext (Prod.ext (Prod.ext (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) x)
      (ComposableArrows.ext₀ rfl))
      (SSet.δ_comp_σ_succ_apply (S := DGAlgebra k) (i := (0 : Fin 1)) (algebraVertex R)))
  have h₀ : (dgPoints (doubledSpec R) : SSet.{u + 1}).δ 0 s = doubledPoint R b' :=
    Subtype.ext (Prod.ext (Prod.ext (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) x)
      (ComposableArrows.ext₀ rfl))
      (SSet.δ_comp_σ_self_apply (S := DGAlgebra k) (i := (0 : Fin 1)) (algebraVertex R)))
  have hs : s ∈ (smoothPoints (doubledSpec R)).obj (op ⦋1⦌) := fun θ => by
    have := animatedAlgebras.quasicategory k
    have := quasicategory_doubledSpec R
    have hp : ∀ t : Bool, IsSmoothPoint (doubledSpec R) (doubledPoint R t).1.1 := fun t =>
      isSmoothPoint_of_isHomInitial _ (isHomInitial_doubledPoint R t)
    have hd : ∀ i, IsSmoothPoint (doubledSpec R) ((dgPoints.point (doubledSpec R)).app _
        ((dgPoints (doubledSpec R) : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op s)) := by
      intro i
      match i with
      | 0 =>
        rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 from
          (SimplexCategory.δ_one_eq_const).symm]
        exact (congrArg (fun v => IsSmoothPoint (doubledSpec R)
          ((dgPoints.point (doubledSpec R)).app _ v)) h₁).mpr (hp b)
      | 1 =>
        rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 from
          (SimplexCategory.δ_zero_eq_const).symm]
        exact (congrArg (fun v => IsSmoothPoint (doubledSpec R)
          ((dgPoints.point (doubledSpec R)).app _ v)) h₀).mpr (hp b')
    refine ⟨?_, ?_, ?_⟩
    · rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp, SimplexCategory.eq_const_of_zero (_ ≫ _)]
      exact hd _
    · rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp, SimplexCategory.eq_const_of_zero (_ ≫ _)]
      exact hd _
    · rw [NatTrans.naturality_apply (dgPoints.point (doubledSpec R) ≫ (doubledSpec R).proj)]
      show animatedAlgebras.IsSmooth ((animatedAlgebras k).map θ.op
        (S.proj.app _ (S.points.σ 0 x)))
      rw [SSet.σ_naturality_apply S.proj, SimplicialObject.σ, ← Functor.map_comp_apply, ← op_comp,
        show θ ≫ SimplexCategory.σ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _]
      exact animatedAlgebras.isSmooth_σ _
  refine ⟨SSet.Edge.mk ⟨s, hs⟩ (Subtype.ext h₁) (Subtype.ext h₀), ?_⟩
  show _ = (DGAlgebra k).σ 0 (algebraVertex R)
  have hid : algebraMapHom (R := R) (S := R) (𝟙 R.1) = 𝟙 (show (semifreeAlgebras k).Obj from R) :=
    Subtype.ext (NatTrans.ext (funext fun _ => CommDGAlgCat.tensorMap_id))
  rw [algebraEdge, hid]
  let R' : (semifreeAlgebras k).Obj := R
  exact (congrArg SSet.Edge.edge ((congrArg
    (fun e : SSet.Edge (nerveEquiv.symm R') (nerveEquiv.symm R') =>
      e.map (CoherentNerve.ofNerve (semifreeAlgebras k).Obj))
    (nerve.edgeMk_id R')).trans (SSet.Edge.map_id _ _))).trans (SSet.Edge.id_edge _)

end DerivedGeometry.Prestack
