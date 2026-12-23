/-
Relabelling the ends of oriented bordisms between bordisms along diffeomorphisms.
-/
import Canon.Bordism.Relabel
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.Bordism.Oriented.Double.DiffeoCat
import Canon.Lemmas.Bordism.Oriented.TwoClassGlue

/-!
# Relabelling the sides of oriented bordisms between bordisms

An orientation-preserving diffeomorphism of an end of two bordisms relabels an oriented bordism
between them: the manifold and its orientation are kept, and the side over that end is read
through the product of the segment with the diffeomorphism.  The classes follow, and the
operation commutes with the compositions and with the classes of mapping cylinders.

## Main definitions

* `BordismB.readOut W g`, `BordismB.readIn W f`: a bordism with an end read through an oriented
  diffeomorphism.
* `BordismB.cylinderCongrDiffeomorph φ`: the product of the segment with a diffeomorphism.
* `BordismB.TwoBordism.Class.relabelOut`, `BordismB.TwoBordism.Class.relabelIn`: relabelled sides.

## Main results

* `Class.relabelOut_vcomp`, `Class.relabelOut_ofDiffeo`, `Class.relabelOut_id`,
  `Class.relabelOut_hglue` and their analogues for the incoming side.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

open ClosedOrientedManifold (OrientedDiffeo)

variable {m : ℕ} {M M' M'' N N' N'' P : ClosedOrientedManifold m}

/-- The bordism `W` with its outgoing end read through `g`. -/
abbrev readOut (W : BordismB M N) (g : OrientedDiffeo N N') : BordismB M N' :=
  W.relabelOut g.1 g.2

/-- The bordism `W` with its incoming end read through `f`. -/
abbrev readIn (W : BordismB M N) (f : OrientedDiffeo M' M) : BordismB M' N :=
  W.relabelIn f.1 f.2

/-- The product of the segment with a diffeomorphism of closed oriented manifolds, as a
diffeomorphism of the cylinders over them. -/
def cylinderCongrDiffeomorph (φ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) :
    (cylinder M).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ (cylinder N).carrier :=
  ((cylinderDiffeomorph M).trans
      ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr φ)).trans
    (cylinderDiffeomorph N).symm

/-- The diffeomorphism `p` from `S` onto `T` lies over the diffeomorphisms `φ` and `ψ` of their
ends: it preserves orientation and near the boundary it carries `S.inCollar (t, x)` to
`T.inCollar (t, φ x)` and
`S.outCollar (t, y)` to `T.outCollar (t, ψ y)`. -/
def IsOver {M' N' : ClosedOrientedManifold m} {S : BordismB M N} {T : BordismB M' N'}
    (φ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M'.carrier) (ψ : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (p : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier) : Prop :=
  S.orientation.Preserves T.orientation p ∧ ∃ ε : ℝ, 0 < ε ∧
    (∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < ε →
      p (S.inCollar q) = T.inCollar (q.1, φ q.2)) ∧
    ∀ q : EuclideanHalfSpace 1 × N.carrier, q.1.1 0 < ε →
      p (S.outCollar q) = T.outCollar (q.1, ψ q.2)

namespace CollarDiffeo

variable {S T : BordismB M N}

/-- An isomorphism of bordisms stays one when the outgoing end of both is relabelled. -/
def relabelOut (p : CollarDiffeo S T) (g : OrientedDiffeo N N') :
    CollarDiffeo (S.readOut g) (T.readOut g) :=
  ⟨p.toDiffeomorph, p.preserves, p.inCollar, by
    obtain ⟨ε, hε, h⟩ := p.outCollar
    exact ⟨ε, hε, fun q hq => h (q.1, g.symm.1 q.2) hq⟩⟩

/-- An isomorphism of bordisms stays one when the incoming end of both is relabelled. -/
def relabelIn (p : CollarDiffeo S T) (f : OrientedDiffeo M' M) :
    CollarDiffeo (S.readIn f) (T.readIn f) :=
  ⟨p.toDiffeomorph, p.preserves, by
    obtain ⟨ε, hε, h⟩ := p.inCollar
    exact ⟨ε, hε, fun q hq => h (q.1, f.1 q.2) hq⟩, p.outCollar⟩

theorem relabelOut_apply (p : CollarDiffeo S T) (g : OrientedDiffeo N N')
    (x : S.carrier) : p.relabelOut g x = p x :=
  rfl

theorem relabelIn_apply (p : CollarDiffeo S T) (f : OrientedDiffeo M' M)
    (x : S.carrier) : p.relabelIn f x = p x :=
  rfl

end CollarDiffeo

namespace TwoBordism

variable {S T U : BordismB M N}

/-- A bordism from `S` to `T` as a bordism between the two relabelled along `g : N ≃ N'`: the
manifold is kept and the side over `N` is read through `[0, 1] × g`. -/
def relabelOut (W : TwoBordism S T) (g : OrientedDiffeo N N') :
    TwoBordism (S.readOut g) (T.readOut g) where
  carrier := W.carrier
  orientation := W.orientation
  sourceCollar := W.sourceCollar
  targetCollar := W.targetCollar
  inCollar := W.inCollar
  outCollar := W.outCollar ∘ Prod.map id (cylinderCongrDiffeomorph g.symm.1)
  isLocalDiffeomorph_sourceCollar := W.isLocalDiffeomorph_sourceCollar
  injective_sourceCollar := W.injective_sourceCollar
  preserves_sourceCollar := W.preserves_sourceCollar
  reverses_targetCollar := W.reverses_targetCollar
  isLocalDiffeomorph_targetCollar := W.isLocalDiffeomorph_targetCollar
  injective_targetCollar := W.injective_targetCollar
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inCollar
  injective_inCollar := W.injective_inCollar
  isLocalDiffeomorph_outCollar :=
    isLocalDiffeomorph_collar_comp (cylinderCongrDiffeomorph g.symm.1)
      W.isLocalDiffeomorph_outCollar
  injective_outCollar :=
    injective_collar_comp (cylinderCongrDiffeomorph g.symm.1).toEquiv
      W.injective_outCollar
  disjoint_range_sourceCollar_targetCollar := W.disjoint_range_sourceCollar_targetCollar
  disjoint_range_inCollar_outCollar :=
    (range_collar_comp (c := W.outCollar)
      (cylinderCongrDiffeomorph g.symm.1).toEquiv).symm ▸ W.disjoint_range_inCollar_outCollar
  exists_sourceCollar_inCollar := W.exists_sourceCollar_inCollar
  exists_sourceCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_outCollar
    exact ⟨ε, hε, fun s t y hs ht => h s t (g.symm.1 y) hs ht⟩
  exists_targetCollar_inCollar := W.exists_targetCollar_inCollar
  exists_targetCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_outCollar
    exact ⟨ε, hε, fun s t y hs ht => h s t (g.symm.1 y) hs ht⟩
  boundary_eq :=
    (image_collar_comp (c := W.outCollar)
      (cylinderCongrDiffeomorph g.symm.1).toEquiv).symm ▸ W.boundary_eq

/-- A bordism from `S` to `T` as a bordism between the two relabelled along `f : M' ≃ M`: the
manifold is kept and the side over `M` is read through `[0, 1] × f`. -/
def relabelIn (W : TwoBordism S T) (f : OrientedDiffeo M' M) :
    TwoBordism (S.readIn f) (T.readIn f) where
  carrier := W.carrier
  orientation := W.orientation
  sourceCollar := W.sourceCollar
  targetCollar := W.targetCollar
  inCollar := W.inCollar ∘ Prod.map id (cylinderCongrDiffeomorph f.1)
  outCollar := W.outCollar
  isLocalDiffeomorph_sourceCollar := W.isLocalDiffeomorph_sourceCollar
  injective_sourceCollar := W.injective_sourceCollar
  preserves_sourceCollar := W.preserves_sourceCollar
  reverses_targetCollar := W.reverses_targetCollar
  isLocalDiffeomorph_targetCollar := W.isLocalDiffeomorph_targetCollar
  injective_targetCollar := W.injective_targetCollar
  isLocalDiffeomorph_inCollar :=
    isLocalDiffeomorph_collar_comp (cylinderCongrDiffeomorph f.1)
      W.isLocalDiffeomorph_inCollar
  injective_inCollar :=
    injective_collar_comp (cylinderCongrDiffeomorph f.1).toEquiv
      W.injective_inCollar
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_outCollar
  injective_outCollar := W.injective_outCollar
  disjoint_range_sourceCollar_targetCollar := W.disjoint_range_sourceCollar_targetCollar
  disjoint_range_inCollar_outCollar :=
    (range_collar_comp (c := W.inCollar)
      (cylinderCongrDiffeomorph f.1).toEquiv).symm ▸ W.disjoint_range_inCollar_outCollar
  exists_sourceCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_inCollar
    exact ⟨ε, hε, fun s t x hs ht => h s t (f.1 x) hs ht⟩
  exists_sourceCollar_outCollar := W.exists_sourceCollar_outCollar
  exists_targetCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_inCollar
    exact ⟨ε, hε, fun s t x hs ht => h s t (f.1 x) hs ht⟩
  exists_targetCollar_outCollar := W.exists_targetCollar_outCollar
  boundary_eq :=
    (image_collar_comp (c := W.inCollar)
      (cylinderCongrDiffeomorph f.1).toEquiv).symm ▸ W.boundary_eq

/-- Equivalent bordisms stay equivalent when their outgoing sides are relabelled. -/
theorem Equiv.relabelOut {W W' : TwoBordism S T} (h : W.Equiv W')
    (g : OrientedDiffeo N N') : (W.relabelOut g).Equiv (W'.relabelOut g) := by
  obtain ⟨ψ, hψ, ε, hε, hs, ht, hi, ho⟩ := h
  exact ⟨ψ, hψ, ε, hε, hs, ht, hi, fun p hp => ho (p.1, cylinderCongrDiffeomorph g.symm.1 p.2) hp⟩

/-- Equivalent bordisms stay equivalent when their incoming sides are relabelled. -/
theorem Equiv.relabelIn {W W' : TwoBordism S T} (h : W.Equiv W')
    (f : OrientedDiffeo M' M) : (W.relabelIn f).Equiv (W'.relabelIn f) := by
  obtain ⟨ψ, hψ, ε, hε, hs, ht, hi, ho⟩ := h
  exact ⟨ψ, hψ, ε, hε, hs, ht, fun p hp => hi (p.1, cylinderCongrDiffeomorph f.1 p.2) hp, ho⟩

namespace Class

/-- The class of bordisms between the relabelled bordisms, for a class between `S` and `T` and a
diffeomorphism `g` of the outgoing end. -/
def relabelOut (η : Class S T) (g : OrientedDiffeo N N') :
    Class (S.readOut g) (T.readOut g) :=
  Quotient.map (fun W => W.relabelOut g) (fun _ _ h => Equiv.relabelOut h g) η

/-- The class of bordisms between the relabelled bordisms, for a class between `S` and `T` and a
diffeomorphism `f` of the incoming end. -/
def relabelIn (η : Class S T) (f : OrientedDiffeo M' M) :
    Class (S.readIn f) (T.readIn f) :=
  Quotient.map (fun W => W.relabelIn f) (fun _ _ h => Equiv.relabelIn h f) η

theorem relabelOut_mk (W : TwoBordism S T) (g : OrientedDiffeo N N') :
    (mk W).relabelOut g = mk (W.relabelOut g) :=
  rfl

theorem relabelIn_mk (W : TwoBordism S T) (f : OrientedDiffeo M' M) :
    (mk W).relabelIn f = mk (W.relabelIn f) :=
  rfl

/-- Relabelling twice is relabelling along the composite. -/
theorem relabelOut_relabelOut (η : Class S T) (g : OrientedDiffeo N N')
    (h : OrientedDiffeo N' N'') :
    (η.relabelOut g).relabelOut h = η.relabelOut (g.comp h) := by
  obtain ⟨W, rfl⟩ := η.exists_rep
  rfl

/-- Relabelling twice is relabelling along the composite. -/
theorem relabelIn_relabelIn (η : Class S T) (f : OrientedDiffeo M' M)
    (e : OrientedDiffeo M'' M') :
    (η.relabelIn f).relabelIn e = η.relabelIn (e.comp f) := by
  obtain ⟨W, rfl⟩ := η.exists_rep
  rfl

/-- The two relabellings commute. -/
theorem relabelIn_relabelOut (η : Class S T) (g : OrientedDiffeo N N')
    (f : OrientedDiffeo M' M) :
    (η.relabelOut g).relabelIn f = (η.relabelIn f).relabelOut g := by
  obtain ⟨W, rfl⟩ := η.exists_rep
  rfl

/-- Relabelling along the identity changes nothing. -/
theorem relabelOut_refl (η : Class S T) :
    η.relabelOut (OrientedDiffeo.refl N) = η := by
  obtain ⟨W, rfl⟩ := η.exists_rep
  rfl

/-- Relabelling along the identity changes nothing. -/
theorem relabelIn_refl (η : Class S T) :
    η.relabelIn (OrientedDiffeo.refl M) = η := by
  obtain ⟨W, rfl⟩ := η.exists_rep
  rfl

/-- Relabelling carries mapping cylinders to mapping cylinders. -/
theorem relabelOut_ofDiffeo (p : CollarDiffeo S T) (g : OrientedDiffeo N N') :
    (ofDiffeo p).relabelOut g = ofDiffeo (p.relabelOut g) :=
  mk_eq_mk_iff.2 ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, 1, one_pos, fun _
      _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Relabelling carries mapping cylinders to mapping cylinders. -/
theorem relabelIn_ofDiffeo (p : CollarDiffeo S T) (f : OrientedDiffeo M' M) :
    (ofDiffeo p).relabelIn f = ofDiffeo (p.relabelIn f) :=
  mk_eq_mk_iff.2 ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, 1, one_pos, fun _
      _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Relabelling carries the class of the cylinder to the class of the cylinder. -/
theorem relabelOut_id (S : BordismB M N) (g : OrientedDiffeo N N') :
    (Class.id S).relabelOut g = Class.id (S.readOut g) :=
  mk_eq_mk_iff.2 ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, 1, one_pos, fun _
      _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Relabelling carries the class of the cylinder to the class of the cylinder. -/
theorem relabelIn_id (S : BordismB M N) (f : OrientedDiffeo M' M) :
    (Class.id S).relabelIn f = Class.id (S.readIn f) :=
  mk_eq_mk_iff.2 ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, 1, one_pos, fun _
      _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Relabelling commutes with the vertical composition. -/
theorem relabelOut_vcomp (η : Class S T) (θ : Class T U) (g : OrientedDiffeo N N') :
    (vcomp η θ).relabelOut g = vcomp (η.relabelOut g) (θ.relabelOut g) := by
  obtain ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, hX, hg, hs, ht, κ₁, κ₂, ε, hε, hi, ho⟩ :=
    isVComp_vcomp η θ
  rw [← hX]
  exact IsVComp.eq_vcomp ⟨W₁.relabelOut g, W₂.relabelOut g, X.relabelOut g, j₁, j₂, rfl, rfl, rfl,
    hg, hs, ht, κ₁, κ₂, ε, hε, hi, fun t u y hu => ho t u (g.symm.1 y) hu⟩

/-- Relabelling commutes with the vertical composition. -/
theorem relabelIn_vcomp (η : Class S T) (θ : Class T U) (f : OrientedDiffeo M' M) :
    (vcomp η θ).relabelIn f = vcomp (η.relabelIn f) (θ.relabelIn f) := by
  obtain ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, hX, hg, hs, ht, κ₁, κ₂, ε, hε, hi, ho⟩ :=
    isVComp_vcomp η θ
  rw [← hX]
  exact IsVComp.eq_vcomp ⟨W₁.relabelIn f, W₂.relabelIn f, X.relabelIn f, j₁, j₂, rfl, rfl, rfl,
    hg, hs, ht, κ₁, κ₂, ε, hε, fun t u x hu => hi t u (f.1 x) hu, ho⟩

variable {S' T' : BordismB N P}

/-- Relabelling the outgoing end of a horizontal composite is relabelling that of the second
factor. -/
theorem relabelOut_hglue (η : Class S T) (θ : Class S' T') (h : OrientedDiffeo P M') :
    (hglue η θ).relabelOut h = hglue η (θ.relabelOut h) := by
  obtain ⟨W, W', X, j, j', rfl, rfl, hX, hA, hB, hc, hin, ⟨ε, hε, hout⟩, hs, ht⟩ :=
    isHComp_hglue η θ
  rw [← hX]
  exact IsHComp.eq_hcomp ⟨W, W'.relabelOut h, X.relabelOut h, j, j', rfl, rfl, rfl,
    hA.relabelOut h.1 h.2, hB.relabelOut h.1 h.2, hc, hin,
    ⟨ε, hε, fun p hp => hout (p.1, cylinderCongrDiffeomorph h.symm.1 p.2) hp⟩, hs, ht⟩ _ _

/-- Relabelling the incoming end of a horizontal composite is relabelling that of the first
factor. -/
theorem relabelIn_hglue (η : Class S T) (θ : Class S' T') (f : OrientedDiffeo M' M) :
    (hglue η θ).relabelIn f = hglue (η.relabelIn f) θ := by
  obtain ⟨W, W', X, j, j', rfl, rfl, hX, hA, hB, hc, ⟨ε, hε, hin⟩, hout, hs, ht⟩ :=
    isHComp_hglue η θ
  rw [← hX]
  exact IsHComp.eq_hcomp ⟨W.relabelIn f, W', X.relabelIn f, j, j', rfl, rfl, rfl,
    hA.relabelIn f.1 f.2, hB.relabelIn f.1 f.2, hc,
    ⟨ε, hε, fun p hp => hin (p.1, cylinderCongrDiffeomorph f.1 p.2) hp⟩, hout, hs, ht⟩ _ _

end Class

end TwoBordism

end BordismB
