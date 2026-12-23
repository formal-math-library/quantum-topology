import Canon.Export.LinkHom.PlanarOver
import Canon.Export.LinkHom.CobordismOver.Sanity
import Canon.BarNatan.ComplexOperation.Sanity
import Canon.Lemmas.Export.LinkHom.PlanarOverLaws

/-!
# Tests for the planar composition over a ring

* Smoothings go into the holes and cobordisms are glued; the operation is linear in each hole,
  and on the classes of integral cobordisms it is the operation over the integers.
* **Planar algebra.** Radial diagrams act as identities, on smoothings and cobordisms and on
  complexes, and placing diagrams into the holes of another composes their actions.
* A closed arc of the diagram is a loop of the composed smoothing.
* The induced complex has the prescribed chain objects and the signed differential.
* Homotopy equivalent complexes have homotopy equivalent images, and the bracket of a composite
  tangle diagram is the image of the brackets of the pieces.
-/

namespace Export.PlanarOverSanity

open CategoryTheory BarNatan

open CobordismOverSanity

variable {k : ℕ} (R : Type) [CommRing R]

section Operation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- A family of smoothings goes to the smoothing placed into the holes. -/
theorem op_obj (D : PlanarArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) :
    (cobordismOverOp R D).obj (fun i => obj R (O i)) = obj R (D.toArcDiagram.smoothing O) :=
  rfl

/-- A family of cobordisms goes to the cobordism glued into the cylinders over the holes. -/
theorem op_cls (D : PlanarArcDiagram ι ks k) {O O' : ∀ i, Smoothing (ks i)}
    (C : ∀ i, Cobordism (O i) (O' i)) :
    (cobordismOverOp R D).map (X := fun i => obj R (O i)) (Y := fun i => obj R (O' i))
        (fun i => cls R (C i)) = cls R (D.toArcDiagram.map C) := by
  refine (multiLiftLin_map_functor_map R _ _ (killsRelLin_cob R D.toArcDiagram D.planar)
    (fun i => Cob3.of (O i)) (fun i => Cob3.of (O' i)) _).trans
    ((multiExtLin_map R _ (fun i => Cob3.of (O i)) (fun i => Cob3.of (O' i)) _).trans ?_)
  exact (congrArg (cob3lToOver R k).map (D.toArcDiagram.coblOp_map D.planar C)).trans
    (map_freeMk R _)

/-- The operation is additive in each hole. -/
theorem op_additive (D : PlanarArcDiagram ι ks k) : IsSlotAdditive (cobordismOverOp R D) :=
  isSlotAdditive_multiLiftLin R (fun i => localRelOver R (ks i)) _
    (killsRelLin_cob R D.toArcDiagram D.planar)

/-- The operation takes multiples in a hole to multiples. -/
theorem op_smul (D : PlanarArcDiagram ι ks k) {X Y : ∀ i, Cob3lOver R (ks i)}
    (f : ∀ i, X i ⟶ Y i) (i : ι) (a : R) (g : X i ⟶ Y i) :
    (cobordismOverOp R D).map (Function.update f i (a • g) : X ⟶ Y) =
      a • (cobordismOverOp R D).map (Function.update f i g : X ⟶ Y) :=
  have : ∀ j, (CategoryTheory.Quotient.functor (localRelOver R (ks j))).Linear R := fun j =>
    Quotient.linear_functor R _ (localRelOver_smul R (ks j))
  multiLiftLin_map_update_smul R (fun j => localRelOver R (ks j)) _
    (killsRelLin_cob R D.toArcDiagram D.planar) f i a g

/-- On integral classes, read over `R`, the operation is the one over the integers. -/
theorem op_cob3lToOver (D : PlanarArcDiagram ι ks k) :
    Functor.pi (fun i => cob3lToOver R (ks i)) ⋙ cobordismOverOp R D =
      D.toArcDiagram.coblOp D.planar ⋙ cob3lToOver R k := by
  have := cob3lToOver_additive R k
  have : ∀ i, (cob3lToOver R (ks i)).Additive := fun i => cob3lToOver_additive R (ks i)
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
  have hL : IsSlotAdditive (Functor.pi (fun i => cob3lToOver R (ks i)) ⋙ cobordismOverOp R D) := by
    intro X Y f i g h
    have e : ∀ u : X i ⟶ Y i,
        (Functor.pi fun i => cob3lToOver R (ks i)).map (Function.update f i u : X ⟶ Y) =
          Function.update ((Functor.pi fun i => cob3lToOver R (ks i)).map f) i
            ((cob3lToOver R (ks i)).map u) := fun u =>
      funext fun j => Function.apply_update (fun j e => (cob3lToOver R (ks j)).map e) f i u j
    simp only [Functor.comp_map, e, (cob3lToOver R (ks i)).map_add]
    exact op_additive R D _ _ _ i _ _
  have hR : IsSlotAdditive (D.toArcDiagram.coblOp D.planar ⋙ cob3lToOver R k) := by
    intro X Y f i g h
    simp only [Functor.comp_map, D.toArcDiagram.isSlotAdditive_coblOp D.planar X Y f i g h,
      (cob3lToOver R k).map_add]
  let q : ∀ i, ((X i).as ⟶ (Y i).as) →ₗ[ℤ] (X i ⟶ Y i) := fun i =>
    haveI : (CategoryTheory.Quotient.functor (localRel (ks i))).Additive :=
      CategoryTheory.Quotient.functor_additive (localRel (ks i)) localRel_add
    (CategoryTheory.Quotient.functor (localRel (ks i))).mapAddHom.toIntLinearMap
  have key : (hL.multilinear X Y).compLinearMap q = (hR.multilinear X Y).compLinearMap q :=
    multilinearMap_ext_embedding (C := fun i => Cob3 (ks i)) (X := fun i => (X i).as)
      (Y := fun i => (Y i).as) fun c => by
    refine ((congrArg (cobordismOverOp R D).map (funext fun i => map_freeMk R _)).trans
      (op_cls R D (O := fun i => Cob3.smoothing (X i).as)
        (O' := fun i => Cob3.smoothing (Y i).as) fun i => Cob3.cob (c i))).trans ?_
    exact ((congrArg (cob3lToOver R k).map (D.toArcDiagram.coblOp_map D.planar
      (P := fun i => Cob3.smoothing (X i).as) (P' := fun i => Cob3.smoothing (Y i).as)
      fun i => Cob3.cob (c i))).trans (map_freeMk R _)).symm
  choose g hg using fun i => (CategoryTheory.Quotient.functor (localRel (ks i))).map_surjective
    (X := (X i).as) (Y := (Y i).as) (f i)
  obtain rfl : (fun i => q i (g i)) = f := funext hg
  exact congrArg (fun m => m g) key

end Operation

section PlanarAlgebra

/-- A radial diagram keeps the arcs of a smoothing. -/
theorem radial_pair (D : PlanarArcDiagram (Fin 1) (fun _ => k) k)
    (hD : D.toArcDiagram = ArcDiagram.radial k) (O : Smoothing k) :
    (Cob3.smoothing ((cobordismOverOp R D).obj fun _ => obj R O).as).pair = O.pair := by
  change (D.toArcDiagram.smoothing fun _ => O).pair = O.pair
  rw [hD]
  exact funext (ArcDiagram.smoothing_pair_radial O)

/-- **Radial diagrams act as identities**, up to a natural isomorphism. -/
theorem radial (D : PlanarArcDiagram (Fin 1) (fun _ => k) k)
    (hD : D.toArcDiagram = ArcDiagram.radial k) :
    Nonempty (cobordismOverOp R D ≅ Pi.eval (fun _ : Fin 1 => Cob3lOver R k) default) :=
  nonempty_cobordismOverOp_radial R D hD

variable {d : ℕ} {ks : Fin d → ℕ}

/-- **Placing diagrams into the holes of another composes their actions**, up to isomorphisms that
are natural in the morphisms. -/
theorem subst (D : PlanarArcDiagram (Fin d) ks k) {n : Fin d → ℕ} {ls : ∀ i, Fin (n i) → ℕ}
    (E : ∀ i, PlanarArcDiagram (Fin (n i)) (ls i) (ks i))
    (F : PlanarArcDiagram (Fin (∑ i, n i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k)
    (hF : D.IsSubst E finSigmaFinEquiv F) :
    ∃ ψ : ∀ X : ∀ i j, Cob3lOver R (ls i j),
        (cobordismOverOp R F).obj
            (fun c => X (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
          (cobordismOverOp R D).obj fun i => (cobordismOverOp R (E i)).obj (X i),
      ∀ (X Y : ∀ i j, Cob3lOver R (ls i j)) (f : ∀ i j, X i j ⟶ Y i j),
        (cobordismOverOp R F).map
            (X := fun c => X (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2)
            (Y := fun c => Y (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2)
            (fun c => f (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≫ (ψ Y).hom =
          (ψ X).hom ≫ (cobordismOverOp R D).map
            (X := fun i => (cobordismOverOp R (E i)).obj (X i))
            (Y := fun i => (cobordismOverOp R (E i)).obj (Y i))
            fun i => (cobordismOverOp R (E i)).map (f i) :=
  exists_cobordismOverOp_subst D E F hF

/-- Radial diagrams act as identities on complexes, up to isomorphism. -/
theorem complex_radial (D : PlanarArcDiagram (Fin 1) (fun _ => k) k)
    (hD : D.toArcDiagram = ArcDiagram.radial k) (Ω : Kom (Mat_ (Cob3lOver R k))) :
    Nonempty (complexOverOp R D (fun _ => Ω) ≅ Ω) :=
  nonempty_complexOverOp_radial R D hD Ω

/-- Placing diagrams into the holes of another composes their actions on complexes, up to
isomorphism. -/
theorem complex_subst (D : PlanarArcDiagram (Fin d) ks k) {n : Fin d → ℕ}
    {ls : ∀ i, Fin (n i) → ℕ} (E : ∀ i, PlanarArcDiagram (Fin (n i)) (ls i) (ks i))
    (F : PlanarArcDiagram (Fin (∑ i, n i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k)
    (hF : D.IsSubst E finSigmaFinEquiv F) (Ω : ∀ i j, Kom (Mat_ (Cob3lOver R (ls i j)))) :
    Nonempty (complexOverOp R F
        (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
      complexOverOp R D fun i => complexOverOp R (E i) (Ω i)) :=
  nonempty_complexOverOp_subst D E F hF Ω

/-- Homotopy equivalent complexes have homotopy equivalent images. -/
theorem complex_homotopyEquiv (D : PlanarArcDiagram (Fin d) ks k)
    {Ω Ω' : ∀ i, Kom (Mat_ (Cob3lOver R (ks i)))}
    (e : ∀ i, HomotopyEquiv (Ω i).obj (Ω' i).obj) :
    Nonempty (HomotopyEquiv (complexOverOp R D Ω).obj (complexOverOp R D Ω').obj) := by
  rw [complexOverOp_eq, complexOverOp_eq]
  exact nonempty_homotopyEquiv_complexOperation (op_additive R D) e

/-- The bracket of a composite tangle diagram is the image of the brackets of the pieces. -/
theorem complex_bracket {ss : Fin d → List Bool} {s : List Bool}
    (D : PlanarArcDiagram (Fin d) (fun i => (ss i).length) s.length)
    (hO : D.toArcDiagram.IsOrientedBy ss s) (T : ∀ i, OrientedTangleDiagram (ss i))
    (lo : LinearOrder (D.toArcDiagram.wireActOriented D.planar hO T).Crossing)
    (so : LinearOrder (D.toArcDiagram.wireActOriented D.planar hO T).State)
    (lo' : ∀ i, LinearOrder (T i).Crossing) (so' : ∀ i, LinearOrder (T i).State) :
    Nonempty (bracketOver R (D.toArcDiagram.wireActOriented D.planar hO T) lo so ≅
      complexOverOp R D fun i => bracketOver R (T i) (lo' i) (so' i)) :=
  nonempty_bracketOver_iso D hO T lo so lo' so'

end PlanarAlgebra

section Complex

variable {d : ℕ} {ks : Fin d → ℕ}

/-- The chain objects: placed smoothings of total degree `r`. -/
theorem complex_X (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (Cob3lOver R (ks i)))) (r : ℤ) (x : ((complexOverOp R D Ω).obj.X r).ι) :
    ∑ i, ((x.1 i).1 : ℤ) = r ∧ ((complexOverOp R D Ω).obj.X r).X x =
      obj R (D.toArcDiagram.smoothing fun i =>
        Cob3.smoothing (((Ω i).obj.X (x.1 i).1).X (x.1 i).2).as) :=
  ⟨x.2, rfl⟩

/-- The differential is the signed sum of the differentials of the factors, and it squares to
zero. -/
theorem complex_d (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (Cob3lOver R (ks i)))) (r : ℤ) :
    (complexOverOp R D Ω).obj.d r (r + 1) =
      operationD (cobordismOverOp R D) (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r :=
  CochainComplex.of_d _ _ r

/-- The differential between summands that differ in one hole only: the planar composition at
one differential and identities, with the sign of the degrees before that hole. -/
theorem complex_d_apply (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (Cob3lOver R (ks i)))) (r : ℤ)
    (x : (operationObj (cobordismOverOp R D) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) r).ι)
    (y : (operationObj (cobordismOverOp R D) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) (r + 1)).ι)
    (i : Fin d) (h : ∀ l, l ≠ i → x.1 l = y.1 l) :
    ((complexOverOp R D Ω).obj.d r (r + 1) :
      Mat_.Hom (operationObj (cobordismOverOp R D) (fun i => (Ω i).obj)
          (fun i => nonzeroDegrees (Ω i)) r)
        (operationObj (cobordismOverOp R D) (fun i => (Ω i).obj)
          (fun i => nonzeroDegrees (Ω i)) (r + 1))) x y =
      (-1 : ℤ) ^ (∑ l ∈ Finset.univ.filter (· < i), ((x.1 l).1 : ℤ)).natAbs •
        (cobordismOverOp R D).map ((fun l => if hl : l = i
          then (Ω l).obj.d (x.1 l).1 (y.1 l).1 (x.1 l).2 (y.1 l).2
          else eqToHom (by rw [h l hl]) :
          ∀ l, (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (x.1 l) ⟶
            (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (y.1 l)) :
          (fun l => (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (x.1 l)) ⟶
            (fun l => (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (y.1 l))) :=
  ((congrFun (congrFun (complex_d R D Ω r) x) y).trans
    (operationComplex_d_apply (op_additive R D) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) r (r + 1) x y).symm).trans
    (ComplexOperationSanity.complexOperation_d_apply_of_eq (op_additive R D) Ω r x y i h)

end Complex

/-- The diagram without holes and without ends made of one closed arc. -/
def circle : PlanarArcDiagram (Fin 0) (fun i => i.elim0) 0 :=
  PlanarArcDiagram.mk (PlanarArcCode.mk
    ⟨fun x => x, fun x => rfl, fun x => x.elim (fun q => q.elim0) (fun y => y.1.elim0), 1⟩
    2 (fun x => x.elim (fun q => q.elim0) (fun y => y.1.elim0)) (fun _ => 0) (fun _ => s(0, 1)))

/-- The complex of the diagram made of one closed arc, with no complexes to place, has the loop
as a summand in degree zero. -/
theorem circle_complex :
    ∃ x : ((complexOverOp R circle fun i => i.elim0).obj.X 0).ι,
      Nonempty (Cob3.smoothing (((complexOverOp R circle fun i => i.elim0).obj.X 0).X x).as).Loop :=
  ⟨⟨fun i => i.elim0, by simp⟩, ⟨Sum.inl (0 : Fin 1)⟩⟩

/-- The diagram with two holes, no marked point and no arc. -/
def twoHoles : PlanarArcDiagram (Fin 2) (fun _ => 0) 0 :=
  PlanarArcDiagram.mk (PlanarArcCode.mk
    ⟨fun x => x, fun _ => rfl, fun x => x.elim (fun q => q.elim0) (fun y => y.2.elim0), 0⟩
    1 (fun _ => 0) (fun _ => 0) Fin.elim0)

/-- The empty smoothing in the degrees `0` and `1`, with the identity as differential. -/
noncomputable def idCone : Kom (Mat_ (Cob3lOver R 0)) :=
  ⟨{ X := fun n => ⟨{_u : Unit // n = 0 ∨ n = 1}, fun _ => obj R (Cob3Sanity.loops 0)⟩
     d := fun i j _ _ => if i + 1 = j then 𝟙 (obj R (Cob3Sanity.loops 0)) else 0
     shape := fun i j h => by ext a b; exact if_neg h
     d_comp_d' := fun i j l hij hjl => by
       ext a c
       have := a.2
       have := c.2
       simp only [ComplexShape.up_Rel] at hij hjl
       omega },
    0, 1, fun n hn => by
      rw [Limits.IsZero.iff_id_eq_zero]
      ext a
      exact absurd a.2 (by omega)⟩

/-- Over a ring that is not zero the cone is nonzero in the degrees `0` and `1`. -/
theorem mem_nonzeroDegrees_idCone [Nontrivial R] {n : ℤ} (hn : n = 0 ∨ n = 1) :
    n ∈ nonzeroDegrees (idCone R) := by
  unfold nonzeroDegrees
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  intro hz
  have h := congrFun (congrFun ((Limits.IsZero.iff_id_eq_zero _).1 hz) ⟨(), hn⟩) ⟨(), hn⟩
  exact one_ne_zero ((smul_id_eq_zero_iff R 1).1 ((one_smul _ _).trans
    ((Mat_.id_apply_self ((idCone R).obj.X n) ⟨(), hn⟩).symm.trans h)))

/-- The summand of bidegree `a`, with values in `0`, `1`, of two cones placed side by side. -/
noncomputable def coneSummand [Nontrivial R] (a : Fin 2 → ℤ) (r : ℤ) (ha : ∀ i, a i = 0 ∨ a i = 1)
    (hr : ∑ i, a i = r) :
    (operationObj (cobordismOverOp R twoHoles) (fun _ => (idCone R).obj)
      (fun _ => nonzeroDegrees (idCone R)) r).ι :=
  ⟨fun i => ⟨⟨a i, mem_nonzeroDegrees_idCone R (ha i)⟩, ⟨(), ha i⟩⟩, hr⟩

/-- Two cones side by side: the differential of the second is unchanged in first degree `0` and
changes its sign in first degree `1`. -/
theorem twoHoles_d [Nontrivial R] :
    ((complexOverOp R twoHoles fun _ => idCone R).obj.d 0 (0 + 1) :
      Mat_.Hom (operationObj (cobordismOverOp R twoHoles) (fun _ => (idCone R).obj)
          (fun _ => nonzeroDegrees (idCone R)) 0)
        (operationObj (cobordismOverOp R twoHoles) (fun _ => (idCone R).obj)
          (fun _ => nonzeroDegrees (idCone R)) (0 + 1)))
        (coneSummand R ![0, 0] 0 (by decide) (by decide))
        (coneSummand R ![0, 1] (0 + 1) (by decide) (by decide)) =
      𝟙 (obj R (twoHoles.toArcDiagram.smoothing fun _ => Cob3Sanity.loops 0)) ∧
    ((complexOverOp R twoHoles fun _ => idCone R).obj.d 1 (1 + 1) :
      Mat_.Hom (operationObj (cobordismOverOp R twoHoles) (fun _ => (idCone R).obj)
          (fun _ => nonzeroDegrees (idCone R)) 1)
        (operationObj (cobordismOverOp R twoHoles) (fun _ => (idCone R).obj)
          (fun _ => nonzeroDegrees (idCone R)) (1 + 1)))
        (coneSummand R ![1, 0] 1 (by decide) (by decide))
        (coneSummand R ![1, 1] (1 + 1) (by decide) (by decide)) =
      -𝟙 (obj R (twoHoles.toArcDiagram.smoothing fun _ => Cob3Sanity.loops 0)) := by
  have hs : (Finset.univ.filter (· < (1 : Fin 2))) = {0} := by decide
  constructor
  · refine (complex_d_apply R twoHoles _ 0 _ _ 1 ?_).trans ?_
    · intro l hl
      fin_cases l
      · rfl
      · exact absurd rfl hl
    · rw [hs, Finset.sum_singleton]
      refine (one_smul ℤ _).trans ((congrArg (cobordismOverOp R twoHoles).map
        (funext fun l => ?_)).trans ((cobordismOverOp R twoHoles).map_id _))
      fin_cases l <;> rfl
  · refine (complex_d_apply R twoHoles _ 1 _ _ 1 ?_).trans ?_
    · intro l hl
      fin_cases l
      · rfl
      · exact absurd rfl hl
    · rw [hs, Finset.sum_singleton]
      refine ((neg_smul (1 : ℤ) _).trans (congrArg Neg.neg (one_smul ℤ _))).trans
        (congrArg Neg.neg ((congrArg (cobordismOverOp R twoHoles).map (funext fun l => ?_)).trans
          ((cobordismOverOp R twoHoles).map_id _)))
      fin_cases l <;> rfl

end Export.PlanarOverSanity
