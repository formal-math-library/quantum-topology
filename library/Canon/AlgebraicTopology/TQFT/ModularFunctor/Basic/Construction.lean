import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Subordinate
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Potentials
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Integration
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Homotopy
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Fibres
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.GlueInjective
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.SeamPotential
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Descent
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Exactness
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.SurfaceTopology
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Stars
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Finiteness
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Circle
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.EmptyDisk
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Annulus
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.BoundaryLocal
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.BoundaryCriterion
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Faces
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.OpenSimplices
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Cones
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Vertices
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Boundary
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Barycentric
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Maps
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Isotopy
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.DisjointUnion
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.GlueMembership
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.GlueInjectivity
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.GlueSurjectivity
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.GlueNaturality
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.GlueAssociativity
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Conjugation
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.AverageMaps
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.AddMarks
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.AverageGlue
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.PairGlue
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Duality
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Reversal


noncomputable section
open CategoryTheory Geometry
open Geometry.SimplicialComplex Set
open Topology TensorProduct ExtendedSurface
open ModularFunctor.LabelSet

namespace DijkgraafWitten

section Inputs

variable (G : Type) [AddCommGroup G] (m : ℕ) [NeZero m]

theorem faceCard : FaceCard := by
  apply Faces.faceCard <;> exact plCont

theorem potHtpy : PotHtpy G := by
  apply Potentials.potHtpy <;> exact potEx G

theorem integrate : Integrate G := by
  apply Integration.integrate <;> first | exact potHtpy G | exact potEx G

theorem circleEx : CircleEx G := by
  apply Circle.circleEx <;> exact integrate G

theorem notBdCrit : NotBdCrit :=
  by apply BoundaryCriterion.notBdCrit <;> exact circleEx (ZMod 2)

theorem bdFace3 : BdFace 3 := by
  apply OpenSimplices.bdFace3 <;>
    first | exact baryCoord | exact notBdCrit | exact faceCard

theorem bdIn2 : BdIn 2 := by
  apply OpenSimplices.bdIn2 <;>
    first | exact bdConvex | exact bdLocal | exact baryCoord | exact faceCard

theorem coneMap : ConeMap := by
  apply Cones.coneMap <;> exact baryCoord

theorem bdVtxS : BdVtxS := by
  apply Vertices.bdVtxS <;>
    first | exact circTop' | exact plCont | exact notBdCrit | exact coneMap

theorem edgeInTri : EdgeInTri :=
  by apply Faces.edgeInTri <;> exact plCont

theorem bdOut2 : BdOut 2 := by
  apply OpenSimplices.Edges.bdOut2 <;>
    first | exact edgeInTri | exact baryCoord | exact notBdCrit | exact faceCard

theorem bdFace2 : BdFace 2 := by
  apply OpenSimplices.Edges.bdFace2 <;> first | exact bdOut2 | exact bdIn2

theorem bdVtxB : BdVtxB := by
  apply Vertices.bdVtxB <;>
    first
    | exact faceCard
    | exact bdFace3
    | exact bdFace2
    | exact bdConvex
    | exact bdLocal
    | exact plCont
    | exact coneMap

theorem finIdx : FinIdx := by
  apply SurfaceTopology.Circles.finIdx <;> first | exact circTop' | exact surfTop0

theorem surfTop : SurfTop := by
  apply SurfaceTopology.Circles.surfTop <;> first | exact finIdx | exact surfTop0

theorem locSimple : LocSimple :=
  by apply Stars.locSimple <;> exact stars

theorem seamPot : SeamPot G := by
  apply SeamPotential.seamPot <;>
    first | exact circTop' | exact fibre | exact locSimple | exact surfTop

theorem circleGen : CircleGen G := by
  apply Circle.circleGen <;> exact subordEq G

theorem annulusDim : AnnulusDim m := by
  apply Annulus.annulusDim <;>
    first
    | exact loopReflect (ZMod m)
    | exact circleEx (ZMod m)
    | exact circleGen (ZMod m)
    | exact homotopyInv (ZMod m)
    | exact circTop'
    | exact surfTop

theorem duMem : DuMem m := by
  apply DisjointUnion.duMem <;> exact surfTop

theorem bunFinite [Finite G] : BunFinite G := by
  apply Finiteness.bunFinite <;> first | exact surfTop | exact subordEq G | exact stars

theorem duBij : DuBij m (duMem m) := by
  apply DisjointUnion.duBij <;>
    first | exact bunFinite (ZMod m) | exact sumSplit (ZMod m) | exact surfTop

theorem glueInj : GlueInj G := by
  apply GlueInjective.glueInj <;>
    first | exact subordEq G | exact locSimple | exact surfTop

theorem glueEx : GlueEx G := by
  apply Descent.glueEx <;>
    first | exact subordEq G | exact integrate G | exact seamPot G | exact surfTop

theorem glueExact : GlueExact G := by
  apply Exactness.glueExact <;>
    first
    | exact loopReflect G
    | exact circleGen G
    | exact glueEx G
    | exact glueInj G
    | exact fibre
    | exact circTop'
    | exact surfTop

theorem avgPull : AvgPull m := by
  apply AverageGlue.avgPull <;>
    first
    | exact glueInj (ZMod m)
    | exact glueExact (ZMod m)
    | exact bunFinite (ZMod m)
    | exact surfTop

theorem bdryTop : BdryTop := by
  apply Boundary.bdryTop <;>
    first
    | exact bdLocal
    | exact bdVtxB
    | exact bdVtxS
    | exact bdFace2
    | exact bdFace3
    | exact faceCard

theorem glueBdry : GlueBdry := by
  apply Boundary.glueBdry <;>
    first | exact surfTop | exact fibre | exact bdLocal | exact bdryTop

theorem glueIdx : GlueIdx := by
  apply Fibres.glueIdx <;> first | exact glueBdry | exact fibre

theorem avgGlue : AvgGlue m := by
  apply AverageGlue.avgGlue <;>
    first
    | exact avgPull m
    | exact avgAddMarks m
    | exact fibre
    | exact glueIdx
    | exact bunFinite (ZMod m)
    | exact surfTop

theorem glueMem : GlueMem m := by
  apply GlueMembership.glueMem <;> first | exact glueIdx | exact surfTop

theorem glueBij : GlueBij m (glueMem m) := by
  have inj := GlueInjectivity.glueInjective m surfTop glueIdx (glueExact (ZMod m)) (glueMem m)
  exact GlueSurjectivity.glueBij m surfTop glueIdx (glueExact (ZMod m)) (glueMem m) inj

theorem glueAssoc : GlueAssoc m (glueMem m) := by
  apply GlueAssociativity.glueAssoc <;>
    first | exact glueBij m | exact glueIdx | exact fibre | exact surfTop

theorem homeoBdry : HomeoBdry :=
  by apply Boundary.homeoBdry <;> first | exact bdLocal | exact bdryTop

theorem avgMap : AvgMap m := by
  apply AverageMaps.avgMap <;>
    first | exact bunFinite (ZMod m) | exact homeoBdry | exact surfTop

theorem avgDu : AvgDu m := by
  apply AverageMaps.avgDu <;>
    first | exact sumSplit (ZMod m) | exact bunFinite (ZMod m) | exact surfTop

theorem mapMem : MapMem m := by
  apply Maps.mapMem <;> first | exact homeoBdry | exact surfTop

theorem glueNat : GlueNat m (glueMem m) := by
  apply GlueNaturality.glueNat <;>
    first
    | exact glueBij m
    | exact mapMem m
    | exact fibre
    | exact homeoBdry
    | exact surfTop

theorem diskDim : DiskDim m := by
  apply EmptyDisk.diskDim <;> exact surfTop

theorem vspFinite : VspFinite m := by
  apply Maps.vspFinite <;> exact bunFinite (ZMod m)

theorem isoInv : IsoInv m := by
  apply Isotopy.isoInv <;>
    first | exact circTop' | exact homotopyInv (ZMod m) | exact surfTop

theorem conjMem : ConjMem m := by
  apply Conjugation.conjMem <;> first | exact loopReflect (ZMod m) | exact surfTop

theorem avgPos : AvgPos m := by
  apply Conjugation.avgPos <;> exact bunFinite (ZMod m)

theorem crossZero : CrossZero m := by
  apply PairGlue.crossZero <;>
    first | exact bunFinite (ZMod m) | exact loopReflect (ZMod m) | exact surfTop

theorem pairGlue : PairGlue m := by
  apply PairGlue.pairGlue <;>
    first
    | exact crossZero m
    | exact avgGlue m
    | exact glueIdx
    | exact loopReflect (ZMod m)
    | exact surfTop

end Inputs


section Fields

variable (n : ℕ) [NeZero n]

abbrev dwPre (k : ℕ) [NeZero k] : PreModularFunctor (Lab k) :=
  PreFunctor.preMF k (mapMem k) (isoInv k) (vspFinite k)

def dwDuIso (k : ℕ) [NeZero k] {Y₁ Y₂ Z : LabeledExtendedSurface (Lab k)}
    (s : _ ≃ₜ _ ⊕ _) (hs : Y₁.IsDisjointUnionVia Y₂ Z s) :
    (dwPre k).space Z ≃ₗ[ℂ]
      (dwPre k).space Y₁ ⊗[ℂ] (dwPre k).space Y₂ :=
  PreFunctor.preMF.duIso k (mapMem k) (isoInv k) (vspFinite k)
    (duMem k) (duBij k) s hs

theorem dwDuIso_naturality (k : ℕ) [NeZero k] :
    ∀ {S₁ S₂ S T₁ T₂ T : LabeledExtendedSurface (Lab k)}
      (s : _ ≃ₜ _ ⊕ _) (hs : S₁.IsDisjointUnionVia S₂ S s)
      (t : _ ≃ₜ _ ⊕ _) (ht : T₁.IsDisjointUnionVia T₂ T t)
      (a₁ : S₁.Hom T₁) (a₂ : S₂.Hom T₂) (a : S.Hom T),
      (∃ b₁ b₂ b, (Quot.mk _ b₁ : MappingClass _ _) = a₁.toExtendedMorphism.mappingClass ∧
        (Quot.mk _ b₂ : MappingClass _ _) = a₂.toExtendedMorphism.mappingClass ∧
        (Quot.mk _ b : MappingClass _ _) = a.toExtendedMorphism.mappingClass ∧
        ∀ x, t (Homeo.toHomeomorph b x) = Sum.map b₁.toHomeomorph b₂.toHomeomorph (s x)) →
      a.toExtendedMorphism.framing =
        a₁.toExtendedMorphism.framing + a₂.toExtendedMorphism.framing →
      ∀ w, dwDuIso k t ht ((dwPre k).map a w) =
        TensorProduct.map ((dwPre k).map a₁).toLinearMap ((dwPre k).map a₂).toLinearMap
          (dwDuIso k s hs w) :=
  PreFunctor.preMF.duIso_naturality k (mapMem k) (isoInv k) (vspFinite k)
    (duMem k) (duBij k)

theorem dwDuIso_assoc (k : ℕ) [NeZero k] :
    ∀ {A B C AB BC T : LabeledExtendedSurface (Lab k)}
      (p : _ ≃ₜ _ ⊕ _) (hp : A.IsDisjointUnionVia B AB p)
      (q : _ ≃ₜ _ ⊕ _) (hq : B.IsDisjointUnionVia C BC q)
      (r : _ ≃ₜ _ ⊕ _) (hr : AB.IsDisjointUnionVia C T r)
      (s : _ ≃ₜ _ ⊕ _) (hs : A.IsDisjointUnionVia BC T s),
      (∀ x, Equiv.sumAssoc _ _ _ (Sum.map p id (r x)) = Sum.map id q (s x)) →
      ∀ w,
        TensorProduct.assoc ℂ _ _ _
            (TensorProduct.map (dwDuIso k p hp).toLinearMap LinearMap.id
              (dwDuIso k r hr w)) =
          TensorProduct.map LinearMap.id (dwDuIso k q hq).toLinearMap
            (dwDuIso k s hs w) := by
  exact PreFunctor.preMF.duIso_assoc k (mapMem k) (isoInv k) (vspFinite k)
    (duMem k) (duBij k)

def dwGlIso (k : ℕ) [NeZero k] {Y : ExtendedSurface}
    {t : Equiv.Perm Y.boundaryIndex} {Z : LabeledExtendedSurface (Lab k)}
    (q : _ ≃ₜ Y.GluedSpace t) (hq : Y.IsGluingVia t Z.toExtendedSurface q) :
    (dwPre k).space Z ≃ₗ[ℂ]
      DirectSum (Y.GluingLabelings t Z q) fun c => (dwPre k).space ⟨Y, c.1⟩ :=
  PreFunctor.preMF.glIso k (mapMem k) (isoInv k) (vspFinite k)
    (glueMem k) (glueBij k) q hq

theorem dwGlIso_naturality (k : ℕ) [NeZero k] :
    ∀ {S T : ExtendedSurface}
      {s : Equiv.Perm S.boundaryIndex} {t : Equiv.Perm T.boundaryIndex}
      {P Q : LabeledExtendedSurface (Lab k)}
      (p : P.toExtendedSurface.carrier ≃ₜ S.GluedSpace s)
      (hp : S.IsGluingVia s P.toExtendedSurface p)
      (q : Q.toExtendedSurface.carrier ≃ₜ T.GluedSpace t)
      (hq : T.IsGluingVia t Q.toExtendedSurface q)
      (g : P.Hom Q) (i : S.GluingLabelings s P p) (j : T.GluingLabelings t Q q)
      (h : (⟨S, i.1⟩ : LabeledExtendedSurface (Lab k)).Hom ⟨T, j.1⟩),
      (∃ (a : Homeo S T) (b : Homeo P.toExtendedSurface Q.toExtendedSurface),
        (Quot.mk _ a : MappingClass _ _) = h.toExtendedMorphism.mappingClass ∧
        (Quot.mk _ b : MappingClass _ _) = g.toExtendedMorphism.mappingClass ∧
        ∀ x, q (b.toHomeomorph (p.symm (S.gluingMap s x))) =
          T.gluingMap t (a.toHomeomorph x)) →
      h.toExtendedMorphism.framing = g.toExtendedMorphism.framing →
      ∀ w, dwGlIso k q hq ((dwPre k).map g w) j =
        (dwPre k).map h (dwGlIso k p hp w i) := by
  exact PreFunctor.preMF.glIso_naturality k (mapMem k) (isoInv k) (vspFinite k)
    (glueMem k) (glueBij k) (glueNat k)

theorem dwGlIso_assoc (k : ℕ) [NeZero k] :
    ∀ {S T : ExtendedSurface}
      {s s₁ : Equiv.Perm S.boundaryIndex} {t : Equiv.Perm T.boundaryIndex}
      {P : LabeledExtendedSurface (Lab k)}
      (p : T.carrier ≃ₜ S.GluedSpace s₁) (hp : S.IsGluingVia s₁ T p)
      (q : P.toExtendedSurface.carrier ≃ₜ T.GluedSpace t)
      (hq : T.IsGluingVia t P.toExtendedSurface q)
      (r : P.toExtendedSurface.carrier ≃ₜ S.GluedSpace s)
      (hr : S.IsGluingVia s P.toExtendedSurface r),
      (∀ x, q (r.symm (S.gluingMap s x)) = T.gluingMap t (p.symm (S.gluingMap s₁ x))) →
      ∀ w (j : T.GluingLabelings t P q) (i : S.GluingLabelings s₁ ⟨T, j.1⟩ p)
        (c : S.GluingLabelings s P r) (hc : i.1 = c.1),
        hc ▸ dwGlIso k (Z := ⟨T, j.1⟩) p hp (dwGlIso k q hq w j) i =
          dwGlIso k r hr w c := by
  exact PreFunctor.preMF.glIso_assoc k (mapMem k) (isoInv k) (vspFinite k)
    (glueMem k) (glueBij k) (glueAssoc k)

def dwS : Lab n → ℂˣ :=
  PreFunctor.preMF.S n

def dwPairing (k : ℕ) [NeZero k] :
    ∀ S, (dwPre k).space S →ₗ[ℂ] (dwPre k).space S.reverse →ₗ[ℂ] ℂ :=
  PreFunctor.preMF.pairing k (mapMem k) (isoInv k) (vspFinite k)
    (bunFinite (ZMod k))

theorem dwPairing_bijective (k : ℕ) [NeZero k] :
    ∀ S, Function.Bijective (dwPairing k S) :=
  fun S => PreFunctor.preMF.pairing_bijective k (mapMem k) (isoInv k) (vspFinite k)
    (bunFinite (ZMod k)) (conjMem k) (avgPos k) (avgRev k) S

theorem dwPairing_reverse (k : ℕ) [NeZero k] :
    ∀ (S : LabeledExtendedSurface (Lab k)) (r : S.reverse.reverse.Hom S),
      (∃ a, (Quot.mk _ a : MappingClass _ _) = r.toExtendedMorphism.mappingClass ∧
        ∀ x, Homeo.toHomeomorph a x = x) →
      r.toExtendedMorphism.framing = 0 →
      ∀ x y, dwPairing k S x y =
        dwPairing k S.reverse y (((dwPre k).map r).symm x) :=
  fun S => PreFunctor.preMF.pairing_reverse k (mapMem k) (isoInv k) (vspFinite k)
    (bunFinite (ZMod k)) (avgRev k) S

theorem dwPairing_map (k : ℕ) [NeZero k] :
    ∀ {S T : LabeledExtendedSurface (Lab k)}
      (g : S.Hom T) (h : S.reverse.Hom T.reverse),
      (∃ a b, (Quot.mk _ a : MappingClass _ _) = g.toExtendedMorphism.mappingClass ∧
        (Quot.mk _ b : MappingClass _ _) = h.toExtendedMorphism.mappingClass ∧
        ∀ x, Homeo.toHomeomorph a x = Homeo.toHomeomorph b x) →
      h.toExtendedMorphism.framing = -g.toExtendedMorphism.framing →
      ∀ x y, dwPairing k T ((dwPre k).map g x) ((dwPre k).map h y) =
        dwPairing k S x y := by
  exact PreFunctor.preMF.pairing_map k (mapMem k) (isoInv k) (vspFinite k)
    (bunFinite (ZMod k)) (avgMap k)

theorem dwPairing_disjointUnion (k : ℕ) [NeZero k] :
    ∀ {A B T : LabeledExtendedSurface (Lab k)}
      (s : _ ≃ₜ _ ⊕ _) (hs : A.IsDisjointUnionVia B T s)
      (hs' : A.reverse.IsDisjointUnionVia B.reverse T.reverse s) x₁ x₂ y₁ y₂,
      dwPairing k T ((dwDuIso k s hs).symm (x₁ ⊗ₜ x₂))
          ((dwDuIso k (Y₁ := A.reverse) (Y₂ := B.reverse) (Z := T.reverse) s hs').symm
            (y₁ ⊗ₜ y₂)) =
        dwPairing k A x₁ y₁ * dwPairing k B x₂ y₂ := by
  exact PreFunctor.preMF.pairing_disjointUnion k (mapMem k) (isoInv k) (vspFinite k)
    (duMem k) (duBij k) (bunFinite (ZMod k)) (avgDu k)

theorem dwPairing_gluing (k : ℕ) [NeZero k] :
    ∀ {S : ExtendedSurface}
      {t : Equiv.Perm S.boundaryIndex} {P : LabeledExtendedSurface (Lab k)}
      (q : _ ≃ₜ S.GluedSpace t) (hq : S.IsGluingVia t P.toExtendedSurface q)
      (hq' : S.reverse.IsGluingVia t P.reverse.toExtendedSurface
        (q.trans (S.gluedSpaceReverse t)))
      (D : Set S.boundaryIndex),
      (∀ i, t i ≠ i → (i ∈ D ↔ t i ∉ D)) → (∀ i ∈ D, t i ≠ i) →
      ∀ x y, dwPairing k P x y =
        ∑ᶠ c : S.GluingLabelings t P q, (∏ᶠ i ∈ D, (dwS k (c.1 i) : ℂ)) *
          dwPairing k ⟨S, c.1⟩ (dwGlIso k (Z := P) q hq x c)
            (dwGlIso k (Y := S.reverse) (Z := P.reverse)
              (q.trans (S.gluedSpaceReverse t)) hq' y (Duality.dualLabeling c)) := by
  exact PreFunctor.preMF.pairing_gluing k (mapMem k) (isoInv k) (vspFinite k)
    (glueMem k) (glueBij k) (bunFinite (ZMod k)) surfTop (pairGlue k)

theorem dwEmptySurface (k : ℕ) [NeZero k] (S : LabeledExtendedSurface (Lab k)) :
    IsEmpty S.toExtendedSurface.carrier →
      Module.finrank ℂ ((dwPre k).space S) = 1 :=
  PreFunctor.preMF.emptySurface k (mapMem k) (isoInv k) (vspFinite k) (emptyDim k) S

theorem dwDisk (k : ℕ) [NeZero k] (S : LabeledExtendedSurface (Lab k)) :
    S.toExtendedSurface.IsDisk → ∀ i,
      (S.label i = one → Module.finrank ℂ ((dwPre k).space S) = 1) ∧
        (S.label i ≠ one → Module.finrank ℂ ((dwPre k).space S) = 0) :=
  PreFunctor.preMF.disk k (mapMem k) (isoInv k) (vspFinite k) (diskDim k) S

theorem dwAnnulus (k : ℕ) [NeZero k] (S : LabeledExtendedSurface (Lab k)) :
    S.toExtendedSurface.IsAnnulus → ∀ i j, i ≠ j →
      (S.label i = dual (S.label j) → Module.finrank ℂ ((dwPre k).space S) = 1) ∧
        (S.label i ≠ dual (S.label j) → Module.finrank ℂ ((dwPre k).space S) = 0) :=
  PreFunctor.preMF.annulus k (mapMem k) (isoInv k) (vspFinite k) (annulusDim k) S

end Fields

end DijkgraafWitten
