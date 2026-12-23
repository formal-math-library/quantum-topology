/-
Slabs of marked Moore bordisms as companions of the unoriented bordism bicategory.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.GraphClass
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedRelabel

/-!
# Canonical cells of the unoriented bordism bicategory of points

Without orientations, too, the companion of a bijection of points is a product.  So mapping
cylinders between 1-morphisms marked by isomorphisms of bordisms are canonical, in particular the
images of graph cells between slabs of marked Moore bordisms, for signs of any kind.

## Main definitions

* `Bridge.Bord2.Unsigned.IsDiffeoCell η`: the class of some mapping cylinder.
* `Bridge.Bord2.Unsigned.markedSlab K`: the marking of the slab of a marked Moore bordism.

## Main results

* `Bridge.Bord2.Unsigned.isCanonical_of_isDiffeoCell`: mapping cylinders between marked
  1-morphisms are canonical.
* `Bridge.Bord2.Unsigned.isCanonical_isGraphCell`: graph cells go to canonical cells.
-/

open Set Filter Topology Manifold CategoryTheory Bicategory
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2.Unsigned

open Canon Unoriented Unoriented.BordismB Unoriented.BordismB.TwoBordism Unoriented.CobBicat
open _root_.BordismB (collarProfile cylinderInCollar cylinderOutCollar cylinderInCollar_fst
  cylinderOutCollar_fst)

section Cells

variable {a b c : CobBicat 0} {f g h : a ⟶ b}

/-- A 2-morphism which is the class of the mapping cylinder of an isomorphism of bordisms. -/
class IsDiffeoCell (η : f ⟶ g) : Prop where
  out : ∃ p : CollarDiffeo (M := a) (N := b) f g, η = (mapCyl p).hom

/-- The class of a mapping cylinder is one. -/
instance isDiffeoCell_mapCyl (p : CollarDiffeo (M := a) (N := b) f g) :
    IsDiffeoCell (mapCyl p).hom :=
  ⟨p, rfl⟩

/-- The inverse of a mapping cylinder is one. -/
instance isDiffeoCell_mapCyl_inv (p : CollarDiffeo (M := a) (N := b) f g) :
    IsDiffeoCell (mapCyl p).inv :=
  ⟨p.symm, rfl⟩

/-- An identity is a mapping cylinder. -/
instance isDiffeoCell_id (f : a ⟶ b) : IsDiffeoCell (𝟙 f) :=
  ⟨CollarDiffeo.refl f, (congrArg Iso.hom (mapCyl_refl f)).symm⟩

/-- The identification of equal 1-morphisms is a mapping cylinder. -/
instance isDiffeoCell_eqToHom (e : f = g) : IsDiffeoCell (eqToHom e) := by
  subst e
  exact isDiffeoCell_id f

/-- A composite of mapping cylinders is one. -/
instance isDiffeoCell_comp (η : f ⟶ g) (θ : g ⟶ h) [hη : IsDiffeoCell η] [hθ : IsDiffeoCell θ] :
    IsDiffeoCell (η ≫ θ) := by
  obtain ⟨p, rfl⟩ := hη.out
  obtain ⟨q, rfl⟩ := hθ.out
  exact ⟨p.trans q, mapCyl_trans_hom p q⟩

/-- A whiskering of a mapping cylinder on the left is one. -/
instance isDiffeoCell_whiskerLeft {f : a ⟶ b} {g g' : b ⟶ c} (η : g ⟶ g')
    [hη : IsDiffeoCell η] : IsDiffeoCell (f ◁ η) := by
  obtain ⟨p, rfl⟩ := hη.out
  exact ⟨_, mapCyl_whiskerLeft f p⟩

/-- A whiskering of a mapping cylinder on the right is one. -/
instance isDiffeoCell_whiskerRight {f f' : a ⟶ b} {g : b ⟶ c} (η : f ⟶ f')
    [hη : IsDiffeoCell η] : IsDiffeoCell (η ▷ g) := by
  obtain ⟨p, rfl⟩ := hη.out
  exact ⟨_, mapCyl_whiskerRight p g⟩

/-- Associators are mapping cylinders. -/
instance isDiffeoCell_associator {d : CobBicat 0} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    IsDiffeoCell (α_ f g h).hom :=
  ⟨_, rfl⟩

/-- Inverse associators are mapping cylinders. -/
instance isDiffeoCell_associator_inv {d : CobBicat 0} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    IsDiffeoCell (α_ f g h).inv :=
  ⟨_, rfl⟩

/-- Left unitors are mapping cylinders. -/
instance isDiffeoCell_leftUnitor (f : a ⟶ b) : IsDiffeoCell (λ_ f).hom :=
  ⟨_, rfl⟩

/-- Inverse left unitors are mapping cylinders. -/
instance isDiffeoCell_leftUnitor_inv (f : a ⟶ b) : IsDiffeoCell (λ_ f).inv :=
  ⟨_, rfl⟩

/-- Right unitors are mapping cylinders. -/
instance isDiffeoCell_rightUnitor (f : a ⟶ b) : IsDiffeoCell (ρ_ f).hom :=
  ⟨_, rfl⟩

/-- Inverse right unitors are mapping cylinders. -/
instance isDiffeoCell_rightUnitor_inv (f : a ⟶ b) : IsDiffeoCell (ρ_ f).inv :=
  ⟨_, rfl⟩

/-- The comparisons of the companion system are mapping cylinders. -/
instance isDiffeoCell_compIso (φ : Tight a b) (ψ : Tight b c) :
    IsDiffeoCell ((companions 0).compIso φ ψ).hom :=
  ⟨_, rfl⟩

/-- The cells of squares are mapping cylinders. -/
theorem isDiffeoCell_cell {a' b' : CobBicat 0} (φ : Tight a a') (ψ : Tight b b') {f : a ⟶ b}
    {g : a' ⟶ b'}
    (p : CollarDiffeo (Unoriented.BordismB.relabelOut f ψ) (Unoriented.BordismB.relabelIn g φ)) :
    IsDiffeoCell (cell φ ψ p).hom := by
  have h₁ : IsDiffeoCell (outUnit ψ f).hom :=
    ⟨_, relOut_mapCyl ψ (squeezeOut f)⟩
  have h₂ : IsDiffeoCell (inUnit φ g).inv := by
    have h : IsDiffeoCell ((relIn φ).map (λ_ g).inv) :=
      ⟨_, relIn_mapCyl φ (squeezeIn g).symm⟩
    have hc : IsDiffeoCell (companionCylinder φ).inv := ⟨(companionDiffeo φ).symm, rfl⟩
    exact isDiffeoCell_comp (hη := h) _ _ (hθ := isDiffeoCell_whiskerRight (hη := hc) _)
  rw [cell_hom]
  exact isDiffeoCell_comp (hη := h₁) _ _
    (hθ := isDiffeoCell_comp (hη := isDiffeoCell_mapCyl p) _ _ (hθ := h₂))

/-- Two mapping cylinders onto a companion are equal. -/
theorem isDiffeoCell_eq {φ : Tight a b} (η θ : f ⟶ companion φ) [hη : IsDiffeoCell η]
    [hθ : IsDiffeoCell θ] : η = θ := by
  obtain ⟨p, rfl⟩ := hη.out
  obtain ⟨q, rfl⟩ := hθ.out
  exact ofDiffeo_eq_of_product (T := companion φ)
    (Unoriented.BordismB.cylinderDiffeomorph a).symm p q

/-- Isomorphic companions come from the same bijection. -/
theorem tight_eq_of_collarDiffeo {φ ψ : Tight a b}
    (p : CollarDiffeo (M := a) (N := b) (companion φ) (companion ψ)) : φ = ψ := by
  refine Diffeomorph.ext fun x => ?_
  have : DiscreteTopology a.carrier := discreteTopology_points
  set c := Unoriented.BordismB.cylinderDiffeomorph a
  set θ : Icc (0 : ℝ) 1 × a.carrier → Icc (0 : ℝ) 1 × a.carrier := fun z => c (p (c.symm z))
  obtain ⟨ε, hε, hin⟩ := p.inCollar
  obtain ⟨ε', hε', hout⟩ := p.outCollar
  have h0 : (halfLineMk 0 : EuclideanHalfSpace 1).1 0 = 0 := by simp [halfLineMk]
  have hcoord : halfLineCoord (halfLineMk 0) = 0 := h0
  have hbot : ∀ y : a.carrier, cylinderInCollar a.carrier (halfLineMk 0, y) =
      ((⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), y) := fun y =>
    Prod.ext (Subtype.ext (by rw [cylinderInCollar_fst, hcoord]; simp [collarProfile])) rfl
  have htop : ∀ y : a.carrier, cylinderOutCollar a.carrier (halfLineMk 0, y) =
      ((⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), y) := fun y =>
    Prod.ext (Subtype.ext (by rw [cylinderOutCollar_fst, hcoord]; simp [collarProfile])) rfl
  have hzero : θ (⟨0, left_mem_Icc.2 zero_le_one⟩, x) = (⟨0, left_mem_Icc.2 zero_le_one⟩, x) := by
    rw [← hbot x]
    exact congrArg c (hin (halfLineMk 0, x) (h0.trans_lt hε))
  have hsnd := snd_eq_of_fix (θ := θ)
    (c.continuous.comp (p.toDiffeomorph.continuous.comp c.symm.continuous)) hzero
    ⟨1, right_mem_Icc.2 zero_le_one⟩
  have e : θ (⟨1, right_mem_Icc.2 zero_le_one⟩, x) =
      (⟨1, right_mem_Icc.2 zero_le_one⟩, ψ.symm (φ x)) := by
    have h := hout (halfLineMk 0, φ x) (h0.trans_lt hε')
    rw [← htop x, ← htop (ψ.symm (φ x))]
    refine congrArg c (Eq.trans ?_ h)
    exact congrArg (fun y => p.toDiffeomorph (cylinderOutCollar a.carrier (halfLineMk 0, y)))
      (φ.symm_apply_apply x).symm
  rw [e] at hsnd
  exact (congrArg ψ hsnd).symm.trans (ψ.apply_symm_apply (φ x)) |>.symm

/-- A mapping cylinder between 1-morphisms marked by mapping cylinders is canonical. -/
theorem isCanonical_of_isDiffeoCell [mf : (companions 0).Marked f] [mg : (companions 0).Marked g]
    [hf : IsDiffeoCell mf.iso.hom] [hg : IsDiffeoCell mg.iso.hom] (η : f ⟶ g)
    [hη : IsDiffeoCell η] : (companions 0).IsCanonical η := by
  have ht : mf.tight = mg.tight := by
    obtain ⟨p, -⟩ := hf.out
    obtain ⟨q, -⟩ := hg.out
    obtain ⟨r, -⟩ := hη.out
    exact tight_eq_of_collarDiffeo (p.symm.trans (r.trans q))
  have he : IsDiffeoCell (eqToHom (congrArg (companions 0).companion ht)) :=
    isDiffeoCell_eqToHom _
  exact ⟨ht, isDiffeoCell_eq (φ := mg.tight) _ _ (hη := isDiffeoCell_comp η _ (hθ := hg))
    (hθ := isDiffeoCell_comp (hη := hf) _ _ (hθ := he))⟩

/-- The marking of an identity is a mapping cylinder. -/
instance isDiffeoCell_iso_id (a : CobBicat 0) :
    IsDiffeoCell (Companions.Marked.iso (K := companions 0) (f := 𝟙 a)).hom :=
  isDiffeoCell_id (𝟙 a)

/-- The marking of a companion is a mapping cylinder. -/
instance isDiffeoCell_iso_companion (φ : (companions 0).Tight a b) :
    IsDiffeoCell
      (Companions.Marked.iso (K := companions 0) (f := (companions 0).companion φ)).hom :=
  isDiffeoCell_id (companion φ)

/-- The marking of a composite is a mapping cylinder when those of the factors are. -/
instance isDiffeoCell_iso_comp (f : a ⟶ b) (g : b ⟶ c) [mf : (companions 0).Marked f]
    [mg : (companions 0).Marked g] [IsDiffeoCell mf.iso.hom] [IsDiffeoCell mg.iso.hom] :
    IsDiffeoCell (Companions.Marked.iso (K := companions 0) (f := f ≫ g)).hom :=
  isDiffeoCell_comp (hη := isDiffeoCell_whiskerRight mf.iso.hom) _ _
    (hθ := isDiffeoCell_comp (hη := isDiffeoCell_whiskerLeft mg.iso.hom) _ _
      (hθ := isDiffeoCell_compIso mf.tight mg.tight))

end Cells

variable {ε : Type} [InvolutiveNeg ε] {X Y : BordismPoints ε}

/-- The tight morphism at the ends of a marked bordism. -/
def endTight (K : MooreBordism X Y) [μ : MooreBordism.Marking K] :
    Tight (unorientedPoints X) (unorientedPoints Y) :=
  unorientedRepTight μ.toRelabelling.target

/-- The slab of a marked bordism is isomorphic to the companion of the map of its ends. -/
theorem exists_markedDiffeo (K : MooreBordism X Y) [μ : MooreBordism.Marking K] :
    Nonempty (CollarDiffeo (M := unorientedPoints X) (N := unorientedPoints Y)
      (unorientedSlabHom K) (companion (endTight K))) := by
  have hs : unorientedRepTight μ.toRelabelling.source = Tight.refl _ :=
    (unorientedRepTight_congr (e' := BordismPoints.DiffeoRep.refl X) μ.source_eq).trans
      (unorientedRepTight_refl X)
  have hR := isCellMap_unorientedRelabelSlab μ.toRelabelling
  rw [hs] at hR
  obtain ⟨q, -⟩ := exists_squareClass_ofShapeEq
    (M := MooreBordism.idOfLength X K.length K.length_nonneg) (N := MooreBordism.id X) rfl
  exact ⟨((squareDiffeo hR).symm).trans
    ((q.trans (unorientedIdDiffeo X)).relabelOut (endTight K))⟩

/-- The marking of the slab of a marked bordism by the companion of the map of its ends. -/
instance markedSlab (K : MooreBordism X Y) [MooreBordism.Marking K] :
    (companions 0).Marked (unorientedSlabHom K) :=
  ⟨endTight K, mapCyl (exists_markedDiffeo K).some⟩

/-- The marking of a slab is a mapping cylinder. -/
instance isDiffeoCell_markedSlab (K : MooreBordism X Y) [MooreBordism.Marking K] :
    IsDiffeoCell (Companions.Marked.iso (K := companions 0) (f := unorientedSlabHom K)).hom :=
  ⟨_, rfl⟩

/-- A graph cell goes to a mapping cylinder. -/
theorem isDiffeoCell_isGraphCell {K K' : X ⟶ Y} (η : K ⟶ K') [TwoCell.IsGraphCell η] :
    IsDiffeoCell (show unorientedSlabHom K ⟶ unorientedSlabHom K' from squareClass η) :=
  exists_squareClass_isGraphCell η |>.elim fun p h => ⟨p, h⟩

/-- A graph cell goes to a canonical cell. -/
theorem isCanonical_isGraphCell {K K' : X ⟶ Y} [MooreBordism.Marking K] [MooreBordism.Marking K']
    (η : K ⟶ K') [TwoCell.IsGraphCell η] :
    (companions 0).IsCanonical
      (show unorientedSlabHom K ⟶ unorientedSlabHom K' from squareClass η) :=
  have := isDiffeoCell_isGraphCell η
  isCanonical_of_isDiffeoCell _

end Bridge.Bord2.Unsigned
