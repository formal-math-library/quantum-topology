import Canon.Lemmas.ComplementaryLemmas.SequentialTower.StrictFiber

/-!
# Homotopy fibres and pullback squares of spectra

If a map of spectra has a lifting of paths, so has every pullback of it, and the two maps have the
same homotopy fibre, up to weak equivalence.
-/

universe u

open CategoryTheory SequentialSpectrum
open scoped unitInterval Topology

noncomputable section

namespace ComplementaryLemmas.SequentialTower

variable {E B E' B' : SequentialSpectrum.{u}}

/-- A commutative square of maps of spectra with sides `p' : E' → B'` and `p : E → B` that is a
pullback on every level: `E'_n` is the space of pairs of a point of `B'_n` and a point of `E_n` with
the same image in `B_n`. -/
structure LevelPullback (p' : E' ⟶ B') (p : E ⟶ B) (a : E' ⟶ E) (b : B' ⟶ B) where
  /-- The square commutes. -/
  w : p' ≫ b = a ≫ p
  /-- The point of `E'_n` given by a pair. -/
  pair (n : ℕ) : C({x : B'.space n × E.space n // Hom.app b n x.1 = Hom.app p n x.2}, E'.space n)
  /-- The first component of a pair. -/
  fst (n : ℕ) (x : {x : B'.space n × E.space n // Hom.app b n x.1 = Hom.app p n x.2}) :
    Hom.app p' n (pair n x) = x.1.1
  /-- The second component of a pair. -/
  snd (n : ℕ) (x : {x : B'.space n × E.space n // Hom.app b n x.1 = Hom.app p n x.2}) :
    Hom.app a n (pair n x) = x.1.2
  /-- A point of `E'_n` is determined by its components. -/
  ext (n : ℕ) {e e' : E'.space n} : Hom.app p' n e = Hom.app p' n e' →
    Hom.app a n e = Hom.app a n e' → e = e'

namespace LevelPullback

variable {p' : E' ⟶ B'} {p : E ⟶ B} {a : E' ⟶ E} {b : B' ⟶ B} (S : LevelPullback p' p a b)

/-- The point at time `t` of a path in `B'_n`, together with the point at time `t` of the lift to
`E_n` of its image. -/
def liftPair (L : PathLifting p) (n : ℕ) : C((fiber p').space n × I,
    {x : B'.space n × E.space n // Hom.app b n x.1 = Hom.app p n x.2}) :=
  ⟨fun x => ⟨((x.1.1.2 : C(I, B'.space n)) x.2,
        L.lift n (Hom.app (fiberMap a b S.w) n x.1, x.2)),
      (L.app_lift n (Hom.app (fiberMap a b S.w) n x.1) x.2).symm⟩,
    Continuous.subtype_mk ((continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp
      continuous_fst)).prodMk continuous_snd)).prodMk ((L.lift n).continuous.comp
        (((Hom.app (fiberMap a b S.w) n).continuous.comp continuous_fst).prodMk
          continuous_snd))) _⟩

/-- The lifting of paths for a pullback of a map with a lifting of paths. -/
def pathLifting (L : PathLifting p) : PathLifting p' where
  lift n := (S.pair n).comp (S.liftPair L n)
  lift_zero n q := S.ext n ((S.fst n _).trans q.2.1) ((S.snd n _).trans (L.lift_zero n _))
  app_lift n _ _ := S.fst n _
  lift_base n t := S.ext n ((S.fst n _).trans (p'.app_base n).symm) ((S.snd n _).trans
    (((congrArg (fun q => L.lift n (q, t)) ((fiberMap a b S.w).app_base n)).trans
      (L.lift_base n t)).trans (a.app_base n).symm))
  lift_structMap n s q t := S.ext (n + 1)
    ((S.fst (n + 1) _).trans ((p'.app_structMap n s (S.pair n (S.liftPair L n (q, t)))).trans
      (congrArg (fun y => B'.structMap n (s, y)) (S.fst n _))).symm)
    ((S.snd (n + 1) _).trans (((congrArg (fun q => L.lift (n + 1) (q, t))
      ((fiberMap a b S.w).app_structMap n s q)).trans (L.lift_structMap n s _ t)).trans
        ((a.app_structMap n s (S.pair n (S.liftPair L n (q, t)))).trans
          (congrArg (fun y => E.structMap n (s, y)) (S.snd n _))).symm))

/-- The map from the strict fibre of `p'` to the strict fibre of `p` of a pullback square. -/
def strictFiberMap : strictFiber p' ⟶ strictFiber p where
  app n := ⟨fun e => ⟨Hom.app a n e.1, (congrArg (fun φ : E' ⟶ B => Hom.app φ n e.1) S.w.symm).trans
      ((congrArg (Hom.app b n) e.2).trans (b.app_base n))⟩,
    Continuous.subtype_mk ((Hom.app a n).continuous.comp continuous_subtype_val) _⟩
  app_base n := Subtype.ext (a.app_base n)
  app_structMap n t e := Subtype.ext (a.app_structMap n t e.1)

/-- A point of the strict fibre of `p` with the base point of `B'_n`. -/
def basePair (n : ℕ) : C((strictFiber p).space n,
    {x : B'.space n × E.space n // Hom.app b n x.1 = Hom.app p n x.2}) :=
  ⟨fun e => ⟨(B'.base n, e.1), (b.app_base n).trans e.2.symm⟩,
    Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _⟩

/-- The map from the strict fibre of `p` to the strict fibre of `p'` of a pullback square. -/
def strictFiberInv : strictFiber p ⟶ strictFiber p' where
  app n := ⟨fun e => ⟨S.pair n (basePair n e), S.fst n _⟩,
    Continuous.subtype_mk ((S.pair n).continuous.comp (basePair n).continuous) _⟩
  app_base n := Subtype.ext (S.ext n ((S.fst n _).trans (p'.app_base n).symm)
    ((S.snd n _).trans (a.app_base n).symm))
  app_structMap n t e := Subtype.ext (S.ext (n + 1)
    ((S.fst (n + 1) _).trans (((p'.app_structMap n t (S.pair n (basePair n e))).trans
      (congrArg (fun y => B'.structMap n (t, y)) (S.fst n _))).trans (B'.structMap_base n t)).symm)
    ((S.snd (n + 1) _).trans ((a.app_structMap n t (S.pair n (basePair n e))).trans
      (congrArg (fun y => E.structMap n (t, y)) (S.snd n _))).symm))

/-- The strict fibres of a pullback square are isomorphic. -/
def strictFiberIso : strictFiber p' ≅ strictFiber p where
  hom := S.strictFiberMap
  inv := S.strictFiberInv
  hom_inv_id := hom_ext fun n e => Subtype.ext (S.ext n ((S.fst n _).trans e.2.symm) (S.snd n _))
  inv_hom_id := hom_ext fun n _ => Subtype.ext (S.snd n _)

/-- In a pullback square of a map with a lifting of paths the homotopy fibres agree. -/
theorem weakEquivalences_fiberMap (L : PathLifting p) :
    weakEquivalences (fiberMap a b S.w) := by
  have h : strictFiberToFiber p' ≫ fiberMap a b S.w = S.strictFiberMap ≫ strictFiberToFiber p :=
    hom_ext fun n e => ContinuousMap.MappingFiber.ext rfl fun _ => b.app_base n
  have h₁ := (S.pathLifting L).weakEquivalences_strictFiberToFiber
  have h₂ : weakEquivalences (S.strictFiberMap ≫ strictFiberToFiber p) :=
    weakEquivalences.comp_mem _ _ (weakEquivalences_of_isIso S.strictFiberIso.hom)
      L.weakEquivalences_strictFiberToFiber
  rw [← h] at h₂
  exact weakEquivalences.of_precomp _ _ h₁ h₂

end LevelPullback

end ComplementaryLemmas.SequentialTower
