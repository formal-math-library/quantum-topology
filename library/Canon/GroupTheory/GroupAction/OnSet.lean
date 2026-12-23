import Mathlib.Algebra.Group.Defs

/-!
# Left actions of a group on a set

The elementary notion, as a map `G × S → S` subject to the identity law and the compatibility law.
`OnSet/Sanity.lean` compares it with Mathlib's `MulAction` and with homomorphisms into the
permutations of `S`, and treats isotropy groups and free actions.
-/

/-- A left action of the group `G` on the set `S`: a map `(g, s) ↦ g s` from `G × S` to `S` for
which the identity element fixes every point and `(g' g) s = g' (g s)` for all `g'`, `g` in `G`
and `s` in `S`.

See more: hesse-schweigert-valentino-frobenius-homotopy-fixed-points p.6 -/
structure GroupActionOnSet (G : Type*) [Group G] (S : Type*) where
  /-- The action map, `(g, s) ↦ g s`. -/
  act : G → S → S
  /-- The identity element acts trivially. -/
  one_act : ∀ s : S, act 1 s = s
  /-- Acting by a product is acting by its factors in turn, the right factor first. -/
  mul_act : ∀ (g' g : G) (s : S), act (g' * g) s = act g' (act g s)
