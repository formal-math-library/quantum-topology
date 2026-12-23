import Canon.Lemmas.ComplementaryLemmas.RingSmash.HomotopyMap
import Canon.Lemmas.ComplementaryLemmas.RingSmash.Lift

/-!
# The multiplication with a map of ring spectra

A map `f : Y → E` of ring spectra gives the map of spectra `E ∧ Y → E`, `e · y ↦ e f(y)`.  Homotopic
maps `f` give the same homomorphisms `π_k(E ∧ Y) → π_kE`.

## Main definitions

* `ComplementaryLemmas.RingSmashProduct.fold`: the map `E ∧ Y → E`.
-/

open CategoryTheory FurtherTheory KTop OrthogonalSpectrum FurtherNotions Topology
open ComplementaryLemmas.OrthogonalPairing ComplementaryLemmas.OrthogonalSmash
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas

/-- The maps out of a smash product that a continuous family of bimorphisms gives form a continuous
family. -/
theorem continuous_desc {X Y Z : OrthogonalSpectrum.{0}} (hZ : HasConvenientLevels Z)
    (b : I → Bimorphism X Y Z) (hb : ∀ n m k h (K : CompHaus.{0}) (f : C(K, X.X n × Y.X m)),
      Continuous fun q : K × I => (b q.2).map n m k h (f q.1).1 (f q.1).2) (k : ℕ) :
    Continuous fun q : Level X Y k × I => (desc (b q.2) hZ).f k q.1 := by
  refine isQuotientMap_quotient_mk'.continuous_lift_prod_left (continuous_sigma_prod fun d => ?_)
  refine (Z.continuous_act k).comp (continuous_fst.fst.prodMk ?_)
  exact (WithGeneratedByTopology.continuous_equiv.comp (continuous_kify_prod
    (g := fun q : (X.X d.1.1 × Y.X d.1.2) × I =>
      (b q.2).map d.1.1 d.1.2 k d.2 q.1.1 q.1.2) (hb _ _ _ d.2))).comp
        (continuous_fst.snd.prodMk continuous_snd)

variable {E Y Y' : OrthogonalRing}

namespace RingSmashProduct

variable (P : RingSmashProduct E Y) (hE : HasConvenientLevels E.toMatrixGroupSpectrum)

/-- The map of spectra `E ∧ Y → E`, `e · y ↦ e f(y)`, for a map `f : Y → E` of ring spectra. -/
def fold (f : Y ⟶ E) : P.ring.toMatrixGroupSpectrum ⟶ E.toMatrixGroupSpectrum :=
  Classical.choose (P.universal _ hE (productPairing (𝟙 E) f)).exists

theorem fold_mul (f : Y ⟶ E) (n m k : ℕ) (h : n + m = k) (x : E.X n) (y : Y.X m) :
    (P.fold hE f).f k (P.ring.μ n m k h (P.inl.f n x) (P.inr.f m y)) = E.μ n m k h x (f.f m y) :=
  Classical.choose_spec (P.universal _ hE (productPairing (𝟙 E) f)).exists n m k h x y

/-- **Homotopic maps** `Y → E` induce the same homomorphisms `π_k(E ∧ Y) → π_kE`. -/
theorem naiveMap_fold_eq (f : I → (Y ⟶ E)) (hf : ∀ n (K : CompHaus.{0}) (p : C(K, Y.X n)),
    Continuous fun q : K × I => (f q.2).f n (p q.1)) (k : ℤ) :
    naiveMap (P.fold hE (f 0)) k = naiveMap (P.fold hE (f 1)) k := by
  let b (t : I) := productPairing (𝟙 E) (f t)
  obtain ⟨ψ, hψ, -⟩ := P.universal _ (smashProduct E.toMatrixGroupSpectrum
    Y.toMatrixGroupSpectrum).convenient (smashProduct E.toMatrixGroupSpectrum
      Y.toMatrixGroupSpectrum).ι
  have h (t : I) : ψ ≫ desc (b t) hE = P.fold hE (f t) :=
    (P.universal _ hE (b t)).unique (fun n m k h x y =>
      (congrArg ((desc (b t) hE).f k) (hψ n m k h x y)).trans (eval_pairWord (b t) h x y))
      (P.fold_mul hE (f t))
  refine naiveMap_eq_of_homotopy (fun n t x => (P.fold hE (f t)).f n x) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun n t => (P.fold hE (f t)).f_base n) fun d n p => ?_
  have hc := continuous_desc hE b (fun n m k h K g => E.continuous_mul h
    (g.continuous.fst.comp continuous_fst) (hf m K ⟨fun x => (g x).2, g.continuous.snd⟩)) n
  refine (hc.comp (((ψ.continuous_f n).comp (p.continuous.comp continuous_snd)).prodMk
    continuous_fst)).congr fun q => ?_
  exact congrArg (fun φ => φ.f n (p q.2)) (h q.1)

end RingSmashProduct

end ComplementaryLemmas
