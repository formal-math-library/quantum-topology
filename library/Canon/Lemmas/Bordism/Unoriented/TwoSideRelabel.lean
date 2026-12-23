/-
Relabelling the ends of bordisms between bordisms along diffeomorphisms of the closed manifolds.
-/
import Canon.Lemmas.Bordism.Unoriented.TwoClassCalculus
import Canon.Lemmas.Bordism.Unoriented.CobBicat
import Canon.Lemmas.Bordism.Unoriented.SumCores

/-!
# Relabelling the sides of bordisms between bordisms

A diffeomorphism `g : N ≃ N'` turns a bordism from `M` to `N` into one from `M` to `N'`, with the
same manifold (`Unoriented.BordismB.relabelOut`).  It does the same to a bordism with corners
between two such bordisms: the side over `N` is read through `[0, 1] × g`.  The classes follow,
and the operation commutes with the compositions and with the classes of mapping cylinders.

## Main definitions

* `Unoriented.BordismB.CollarDiffeo.relabelOut`, `relabelIn`: the same diffeomorphism, between
  the relabelled bordisms.
* `Unoriented.BordismB.TwoBordism.relabelOut`, `relabelIn` and
  `Unoriented.BordismB.TwoBordism.Class.relabelOut`, `relabelIn`: relabelled sides.

## Main results

* `Class.relabelOut_vcomp`, `Class.relabelOut_ofDiffeo`, `Class.relabelOut_id`,
  `Class.relabelOut_hglue` and their analogues for the incoming side.
-/

open scoped Manifold ContDiff
open Set Function

namespace Unoriented

noncomputable section

namespace BordismB

variable {m : ℕ} {M M' M'' N N' N'' P : ClosedManifold m}

namespace CollarDiffeo

variable {S T : BordismB M N}

/-- An isomorphism of bordisms stays one when the outgoing end of both is relabelled. -/
def relabelOut (p : CollarDiffeo S T) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) :
    CollarDiffeo (S.relabelOut g) (T.relabelOut g) where
  toDiffeomorph := p.toDiffeomorph
  inCollar := p.inCollar
  outCollar := by
    obtain ⟨ε, hε, h⟩ := p.outCollar
    exact ⟨ε, hε, fun q hq => h (q.1, g.symm q.2) hq⟩

/-- An isomorphism of bordisms stays one when the incoming end of both is relabelled. -/
def relabelIn (p : CollarDiffeo S T) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier) :
    CollarDiffeo (S.relabelIn f) (T.relabelIn f) where
  toDiffeomorph := p.toDiffeomorph
  inCollar := by
    obtain ⟨ε, hε, h⟩ := p.inCollar
    exact ⟨ε, hε, fun q hq => h (q.1, f q.2) hq⟩
  outCollar := p.outCollar

theorem relabelOut_apply (p : CollarDiffeo S T) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (x : S.carrier) : p.relabelOut g x = p x :=
  rfl

theorem relabelIn_apply (p : CollarDiffeo S T) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (x : S.carrier) : p.relabelIn f x = p x :=
  rfl

end CollarDiffeo

namespace TwoBordism

variable {S T U : BordismB M N}

/-- A bordism from `S` to `T` as a bordism between the two relabelled along `g : N ≃ N'`: the
manifold is kept and the side over `N` is read through `[0, 1] × g`. -/
def relabelOut (W : TwoBordism S T) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) :
    TwoBordism (S.relabelOut g) (T.relabelOut g) where
  carrier := W.carrier
  sourceCollar := W.sourceCollar
  targetCollar := W.targetCollar
  inCollar := W.inCollar
  outCollar := W.outCollar ∘ Prod.map id (cylinderCongrDiffeomorph g.symm)
  isLocalDiffeomorph_sourceCollar := W.isLocalDiffeomorph_sourceCollar
  injective_sourceCollar := W.injective_sourceCollar
  isLocalDiffeomorph_targetCollar := W.isLocalDiffeomorph_targetCollar
  injective_targetCollar := W.injective_targetCollar
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inCollar
  injective_inCollar := W.injective_inCollar
  isLocalDiffeomorph_outCollar :=
    _root_.BordismB.isLocalDiffeomorph_collar_comp (cylinderCongrDiffeomorph g.symm)
      W.isLocalDiffeomorph_outCollar
  injective_outCollar :=
    _root_.BordismB.injective_collar_comp (cylinderCongrDiffeomorph g.symm).toEquiv
      W.injective_outCollar
  disjoint_range_sourceCollar_targetCollar := W.disjoint_range_sourceCollar_targetCollar
  disjoint_range_inCollar_outCollar :=
    (_root_.BordismB.range_collar_comp (c := W.outCollar)
      (cylinderCongrDiffeomorph g.symm).toEquiv).symm ▸ W.disjoint_range_inCollar_outCollar
  exists_sourceCollar_inCollar := W.exists_sourceCollar_inCollar
  exists_sourceCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_outCollar
    exact ⟨ε, hε, fun s t y hs ht => h s t (g.symm y) hs ht⟩
  exists_targetCollar_inCollar := W.exists_targetCollar_inCollar
  exists_targetCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_outCollar
    exact ⟨ε, hε, fun s t y hs ht => h s t (g.symm y) hs ht⟩
  boundary_eq :=
    (_root_.BordismB.image_collar_comp (c := W.outCollar)
      (cylinderCongrDiffeomorph g.symm).toEquiv).symm ▸ W.boundary_eq

/-- A bordism from `S` to `T` as a bordism between the two relabelled along `f : M' ≃ M`: the
manifold is kept and the side over `M` is read through `[0, 1] × f`. -/
def relabelIn (W : TwoBordism S T) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier) :
    TwoBordism (S.relabelIn f) (T.relabelIn f) where
  carrier := W.carrier
  sourceCollar := W.sourceCollar
  targetCollar := W.targetCollar
  inCollar := W.inCollar ∘ Prod.map id (cylinderCongrDiffeomorph f)
  outCollar := W.outCollar
  isLocalDiffeomorph_sourceCollar := W.isLocalDiffeomorph_sourceCollar
  injective_sourceCollar := W.injective_sourceCollar
  isLocalDiffeomorph_targetCollar := W.isLocalDiffeomorph_targetCollar
  injective_targetCollar := W.injective_targetCollar
  isLocalDiffeomorph_inCollar :=
    _root_.BordismB.isLocalDiffeomorph_collar_comp (cylinderCongrDiffeomorph f)
      W.isLocalDiffeomorph_inCollar
  injective_inCollar :=
    _root_.BordismB.injective_collar_comp (cylinderCongrDiffeomorph f).toEquiv
      W.injective_inCollar
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_outCollar
  injective_outCollar := W.injective_outCollar
  disjoint_range_sourceCollar_targetCollar := W.disjoint_range_sourceCollar_targetCollar
  disjoint_range_inCollar_outCollar :=
    (_root_.BordismB.range_collar_comp (c := W.inCollar)
      (cylinderCongrDiffeomorph f).toEquiv).symm ▸ W.disjoint_range_inCollar_outCollar
  exists_sourceCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_inCollar
    exact ⟨ε, hε, fun s t x hs ht => h s t (f x) hs ht⟩
  exists_sourceCollar_outCollar := W.exists_sourceCollar_outCollar
  exists_targetCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_inCollar
    exact ⟨ε, hε, fun s t x hs ht => h s t (f x) hs ht⟩
  exists_targetCollar_outCollar := W.exists_targetCollar_outCollar
  boundary_eq :=
    (_root_.BordismB.image_collar_comp (c := W.inCollar)
      (cylinderCongrDiffeomorph f).toEquiv).symm ▸ W.boundary_eq

/-- Equivalent bordisms stay equivalent when their outgoing sides are relabelled. -/
theorem Equiv.relabelOut {W W' : TwoBordism S T} (h : W.Equiv W')
    (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) : (W.relabelOut g).Equiv (W'.relabelOut g) := by
  obtain ⟨ψ, ε, hε, hs, ht, hi, ho⟩ := h
  exact ⟨ψ, ε, hε, hs, ht, hi, fun p hp => ho (p.1, cylinderCongrDiffeomorph g.symm p.2) hp⟩

/-- Equivalent bordisms stay equivalent when their incoming sides are relabelled. -/
theorem Equiv.relabelIn {W W' : TwoBordism S T} (h : W.Equiv W')
    (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier) : (W.relabelIn f).Equiv (W'.relabelIn f) := by
  obtain ⟨ψ, ε, hε, hs, ht, hi, ho⟩ := h
  exact ⟨ψ, ε, hε, hs, ht, fun p hp => hi (p.1, cylinderCongrDiffeomorph f p.2) hp, ho⟩

namespace Class

/-- The class of bordisms between the relabelled bordisms, for a class between `S` and `T` and a
diffeomorphism `g` of the outgoing end. -/
def relabelOut (η : Class S T) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) :
    Class (S.relabelOut g) (T.relabelOut g) :=
  Quotient.map (fun W => W.relabelOut g) (fun _ _ h => Equiv.relabelOut h g) η

/-- The class of bordisms between the relabelled bordisms, for a class between `S` and `T` and a
diffeomorphism `f` of the incoming end. -/
def relabelIn (η : Class S T) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier) :
    Class (S.relabelIn f) (T.relabelIn f) :=
  Quotient.map (fun W => W.relabelIn f) (fun _ _ h => Equiv.relabelIn h f) η

theorem relabelOut_mk (W : TwoBordism S T) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) :
    (mk W).relabelOut g = mk (W.relabelOut g) :=
  rfl

theorem relabelIn_mk (W : TwoBordism S T) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier) :
    (mk W).relabelIn f = mk (W.relabelIn f) :=
  rfl

/-- Relabelling twice is relabelling along the composite. -/
theorem relabelOut_relabelOut (η : Class S T) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (h : N'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N''.carrier) :
    (η.relabelOut g).relabelOut h = η.relabelOut (g.trans h) := by
  obtain ⟨W, rfl⟩ := η.exists_rep
  rfl

/-- Relabelling twice is relabelling along the composite. -/
theorem relabelIn_relabelIn (η : Class S T) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (e : M''.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M'.carrier) :
    (η.relabelIn f).relabelIn e = η.relabelIn (e.trans f) := by
  obtain ⟨W, rfl⟩ := η.exists_rep
  rfl

/-- The two relabellings commute. -/
theorem relabelIn_relabelOut (η : Class S T) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier) :
    (η.relabelOut g).relabelIn f = (η.relabelIn f).relabelOut g := by
  obtain ⟨W, rfl⟩ := η.exists_rep
  rfl

/-- Relabelling along the identity changes nothing. -/
theorem relabelOut_refl (η : Class S T) :
    η.relabelOut (Diffeomorph.refl (𝓡 m) N.carrier ∞) = η := by
  obtain ⟨W, rfl⟩ := η.exists_rep
  rfl

/-- Relabelling along the identity changes nothing. -/
theorem relabelIn_refl (η : Class S T) :
    η.relabelIn (Diffeomorph.refl (𝓡 m) M.carrier ∞) = η := by
  obtain ⟨W, rfl⟩ := η.exists_rep
  rfl

/-- Relabelling carries mapping cylinders to mapping cylinders. -/
theorem relabelOut_ofDiffeo (p : CollarDiffeo S T) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) :
    (ofDiffeo p).relabelOut g = ofDiffeo (p.relabelOut g) :=
  mk_eq_mk_iff.2 ⟨Diffeomorph.refl _ _ _, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Relabelling carries mapping cylinders to mapping cylinders. -/
theorem relabelIn_ofDiffeo (p : CollarDiffeo S T) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier) :
    (ofDiffeo p).relabelIn f = ofDiffeo (p.relabelIn f) :=
  mk_eq_mk_iff.2 ⟨Diffeomorph.refl _ _ _, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Relabelling carries the class of the cylinder to the class of the cylinder. -/
theorem relabelOut_id (S : BordismB M N) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) :
    (Class.id S).relabelOut g = Class.id (S.relabelOut g) :=
  mk_eq_mk_iff.2 ⟨Diffeomorph.refl _ _ _, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Relabelling carries the class of the cylinder to the class of the cylinder. -/
theorem relabelIn_id (S : BordismB M N) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier) :
    (Class.id S).relabelIn f = Class.id (S.relabelIn f) :=
  mk_eq_mk_iff.2 ⟨Diffeomorph.refl _ _ _, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Relabelling commutes with the vertical composition. -/
theorem relabelOut_vcomp (η : Class S T) (θ : Class T U)
    (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) :
    (vcomp η θ).relabelOut g = vcomp (η.relabelOut g) (θ.relabelOut g) := by
  obtain ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, hX, hc, hi, hr, hl₁, hl₂, hb, hs, ht, hM, -, ε, hε,
    hi₁, hi₂, ho₁, ho₂⟩ := isVComp_vcomp η θ
  rw [← hX]
  refine IsVComp.eq_vcomp (k₁ := stdLower) (k₂ := stdUpper)
    ⟨W₁.relabelOut g, W₂.relabelOut g, X.relabelOut g, j₁, j₂, rfl, rfl, rfl, hc, hi, hr, hl₁,
      hl₂, hb, hs, ht, hM, isGluing_cylinderMap_std N', ε, hε, hi₁, hi₂, fun p hp => ?_,
      fun p hp => ?_⟩
  · exact ho₁ (p.1, cylinderCongrDiffeomorph g.symm p.2) hp
  · exact ho₂ (p.1, cylinderCongrDiffeomorph g.symm p.2) hp

/-- Relabelling commutes with the vertical composition. -/
theorem relabelIn_vcomp (η : Class S T) (θ : Class T U)
    (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier) :
    (vcomp η θ).relabelIn f = vcomp (η.relabelIn f) (θ.relabelIn f) := by
  obtain ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, hX, hc, hi, hr, hl₁, hl₂, hb, hs, ht, -, hN, ε, hε,
    hi₁, hi₂, ho₁, ho₂⟩ := isVComp_vcomp η θ
  rw [← hX]
  refine IsVComp.eq_vcomp (k₁ := stdLower) (k₂ := stdUpper)
    ⟨W₁.relabelIn f, W₂.relabelIn f, X.relabelIn f, j₁, j₂, rfl, rfl, rfl, hc, hi, hr, hl₁,
      hl₂, hb, hs, ht, isGluing_cylinderMap_std M', hN, ε, hε, fun p hp => ?_, fun p hp => ?_,
      ho₁, ho₂⟩
  · exact hi₁ (p.1, cylinderCongrDiffeomorph f p.2) hp
  · exact hi₂ (p.1, cylinderCongrDiffeomorph f p.2) hp

variable {S' T' : BordismB N P}

/-- Relabelling the outgoing end of a horizontal composite is relabelling that of the second
factor. -/
theorem relabelOut_hglue (η : Class S T) (θ : Class S' T')
    (h : P.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M'.carrier) :
    (hglue η θ).relabelOut h = hglue η (θ.relabelOut h) := by
  obtain ⟨W, W', X, j, j', rfl, rfl, hX, ⟨hA, hB⟩, hc, hi, hr, hl, hl', hb, hst, hin,
    ε, hε, hout⟩ := isHComp_hcomp (isGluing_glueL_glueR S S') (isGluing_glueL_glueR T T') η θ
  unfold hglue
  rw [← hX]
  exact IsHComp.eq_hcomp
    ⟨W, W'.relabelOut h, X.relabelOut h, j, j', rfl, rfl, rfl, ⟨hA.relabelOut h, hB.relabelOut h⟩,
      hc, hi, hr, hl, hl', hb, hst, hin, ε, hε,
      fun p hp => hout (p.1, cylinderCongrDiffeomorph h.symm p.2) hp⟩ _ _

/-- Relabelling the incoming end of a horizontal composite is relabelling that of the first
factor. -/
theorem relabelIn_hglue (η : Class S T) (θ : Class S' T')
    (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier) :
    (hglue η θ).relabelIn f = hglue (η.relabelIn f) θ := by
  obtain ⟨W, W', X, j, j', rfl, rfl, hX, ⟨hA, hB⟩, hc, hi, hr, hl, hl', hb, hst,
    ⟨ε, hε, hin⟩, hout⟩ := isHComp_hcomp (isGluing_glueL_glueR S S') (isGluing_glueL_glueR T T') η θ
  unfold hglue
  rw [← hX]
  exact IsHComp.eq_hcomp
    ⟨W.relabelIn f, W', X.relabelIn f, j, j', rfl, rfl, rfl, ⟨hA.relabelIn f, hB.relabelIn f⟩,
      hc, hi, hr, hl, hl', hb, hst,
      ⟨ε, hε, fun p hp => hin (p.1, cylinderCongrDiffeomorph f p.2) hp⟩, hout⟩ _ _

end Class

end TwoBordism

end BordismB

end

end Unoriented
