import Canon.Lemmas.ComplementaryLemmas.LinearSphere.Loop

/-!
# The cocycle of a suspended map

Let `t` be a function on a space `X` with values in the unit interval that is `0` or `1` on the
image of `Y`. The product of the loop of points of the circle at `t` with a map `f` is zero on `Y`,
and its cocycle is the image of that of `f` where `t` is `1` under the connecting homomorphism.

## Main results

* `ComplementaryLemmas.LinearSphere.exists_coboundary_suspension`
-/

open AlgebraicTopology CategoryTheory Opposite Simplicial
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.LinearSphere

variable {R : Type} [CommRing R] {X Y : TopCat.{0}} {n : ℕ}

/-- A function on a simplex with values `0` and `1` is constant. -/
theorem eq_of_forall_eq_zero_or_eq_one {g : C(stdSimplex ℝ (Fin (n + 1)), I)}
    (h : ∀ z, g z = 0 ∨ g z = 1) (z w : stdSimplex ℝ (Fin (n + 1))) : g z = g w := by
  have : PathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_stdSimplex _)
  have key {z w : stdSimplex ℝ (Fin (n + 1))} (hz : g z = 0) (hw : g w = 1) : False := by
    obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge (c := (1 / 2 : ℝ))
      (continuous_subtype_val.comp g.continuous) ⟨z, by simp [hz]⟩ ⟨w, by norm_num [hw]⟩
    rcases h x with h | h <;> norm_num [h] at hx
  rcases h z with hz | hz <;> rcases h w with hw | hw
  exacts [hz.trans hw.symm, (key hz hw).elim, (key hw hz).elim, hz.trans hw.symm]

/-- The cocycle of the suspended map is the coboundary of an extension of the cocycle on `Y`, up to
a relative coboundary. -/
theorem exists_coboundary_suspension {i : C(Y, X)} {t : C(X, I)} {f : C(X, LinearSphere R n)}
    {b : C(Y, LinearSphere R n)} {p : C(X, LinearSphere R (n + 1))}
    (hb : ∀ y, t (i y) = 0 ∧ b y = (OrthogonalSpectrum.reducedLinearization R).base n ∨
      t (i y) = 1 ∧ b y = f (i y))
    (hp : ∀ x, p x = LinearSphereRing.product (Nat.add_comm 1 n) (loop R (t x)) (f x)) :
    ∃ a : (TopCat.toSSet.obj X) _⦋n⦌ → R,
      SSet.pullCochain (TopCat.toSSet.map (TopCat.ofHom i)) a = mapCocycle b ∧
      mapCocycle p - SSet.coboundary a ∈
        relativeSingularCoboundaries R R X {Set.range i} (n + 1) := by
  obtain ⟨φ, h0, h1, hφ⟩ := exists_coboundary_eq_loop R
  let ψ : (TopCat.toSSet.obj X) _⦋0⦌ → R := fun s => φ (t (TopCat.toSSetObjEquiv X _ s default))
  have hψ : SSet.coboundary ψ = mapCocycle ((loop R).comp t) :=
    (SSet.coboundary_pullCochain (TopCat.toSSet.map (TopCat.ofHom (Y := I) t)) _).trans
      (congrArg (SSet.pullCochain _) hφ)
  refine ⟨cochainCupAux (LinearMap.mul R R) 0 n n ψ (mapCocycle f), funext fun s => ?_, ?_⟩
  · let g := TopCat.toSSetObjEquiv Y _ s
    have hc := eq_of_forall_eq_zero_or_eq_one (g := t.comp (i.comp g))
      fun z => (hb (g z)).imp And.left And.left
    let s' := (TopCat.toSSet.map (TopCat.ofHom i)).app _ s
    have e : cochainCupAux (LinearMap.mul R R) 0 n n ψ (mapCocycle f) s' =
        φ (t (i (g (stdSimplex.map (frontFace 0 n) default)))) * mapCocycle f s' := by
      refine congrArg₂ (· * ·) (congrArg (φ ∘ t) (TopCat.toSSetObjEquiv_naturality_apply _ _ _))
        (congrArg (mapCocycle f) ?_)
      have hid : backFace n n = 𝟙 _ :=
        simplexHom_ext_val _ _ fun j => show n - (n - (j : ℕ)) = j by omega
      rw [hid, op_id, Functor.map_id_apply]
    refine e.trans ?_
    rcases hb (g (stdSimplex.map (frontFace 0 n) default)) with h | h
    · rw [h.1, h0, zero_mul, mapCocycle_eq_zero fun z => ?_]
      exact ((hb (g z)).resolve_right fun h' =>
        zero_ne_one ((h.1.symm.trans (hc _ _)).trans h'.1)).2
    · rw [h.1, h1, one_mul]
      refine congrArg (universal R n) (congrArg (TopCat.toSSetObjEquiv
        (TopCat.of (LinearSphere R n)) _).symm (?_ : f.comp (i.comp g) = b.comp g))
      exact ContinuousMap.ext fun z => ((hb (g z)).resolve_left fun h' =>
        zero_ne_one (h'.1.symm.trans ((hc _ _).trans h.1))).2.symm
  · rw [coboundary_cochainCupAux (zero_add n) ψ (coboundary_mapCocycle f), hψ]
    refine mapCocycle_product_sub_mem (Nat.add_comm 1 n) hp ?_
    rintro _ ⟨y, rfl⟩
    exact loop_eq_base ((hb y).imp And.left And.left)

end ComplementaryLemmas.LinearSphere
