/-
Non-vanishing of J♯ and the Tait colouring conjecture: statements.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Finiteness.Defs
import Canon.InstantonFloer.Webs.SharpWeb

/-!
# Instanton homology of webs: statements

* `InstantonWeb.subsingleton_homology_iff_isEmbeddedBridge`: `J♯(K)` vanishes exactly for the webs
  with an embedded bridge.
* `InstantonWeb.finrank_homology_eq_taitCount`: the Tait colouring conjecture for planar webs.
-/

namespace InstantonWeb

/-- **Non-vanishing of `J♯`.**  For every web `K` in space auxiliary data exist, and for all of
them the `ZMod 2` vector space `J♯(K)` is finite dimensional, and it is zero if and only if some
edge of `K` is an embedded bridge.

Catalogue: qt-thm-w-non-vanishing-of-j-exactly-for-webs-without-an-e
First proved or stated (we believe): Kronheimer, Mrowka (2015), Tait colorings, and an instanton homology for webs and foams. -/
theorem subsingleton_homology_iff_isEmbeddedBridge (K : Web) :
    Nonempty (SharpData K) ∧ ∀ a : SharpData K, Module.Finite (ZMod 2) a.homology ∧
      (Subsingleton a.homology ↔ ∃ e : K.Edge, K.IsEmbeddedBridge e) := sorry

/-- **The Tait colouring conjecture of Kronheimer and Mrowka.**  For every planar web `K`
auxiliary data exist, and for all of them the dimension over `ZMod 2` of `J♯(K)` is the number of
Tait colourings of `K`.

Catalogue: qt-thm-w-kronheimermrowka-tait-colouring-conjecture-for-p
First proved or stated (we believe): Kronheimer, Mrowka (2015), Tait colorings, and an instanton homology for webs and foams. -/
theorem finrank_homology_eq_taitCount (K : Web) (hK : K.IsPlanar) :
    Nonempty (SharpData K) ∧ ∀ a : SharpData K, Module.Finite (ZMod 2) a.homology ∧
      Module.finrank (ZMod 2) a.homology = K.taitCount := sorry

end InstantonWeb
