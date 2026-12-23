import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.Laws
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.Universal

/-!
# Naive homotopy groups are functors

A map `f : X → Y` of symmetric spectra of spaces induces homomorphisms `π̂_k X → π̂_k Y`, which
respect the action of the injection monoid and the pairings under multimorphisms.

## Main definitions

* `ComplementaryLemmas.naiveMap`: the induced homomorphism.
-/

open CategoryTheory OnePoint SymmetricSpectrum

noncomputable section

universe u

namespace ComplementaryLemmas

variable {X Y W : SymmetricSpectrum.{u}} {k : ℤ}

namespace LoopRep

/-- The composite of a loop in `X` and a map `X → Y`. -/
def map (f : X ⟶ Y) (p : LoopRep X k) : LoopRep Y k where
  level := p.level
  dim := p.dim
  dim_eq := p.dim_eq
  loop := ⟨(f.app p.level).comp p.loop.1, fun t ht =>
    (congrArg (f.app p.level) (p.loop.2 t ht)).trans (f.base _)⟩

/-- Suspension of a composite. -/
theorem map_stab (f : X ⟶ Y) (p : LoopRep X k) (m : ℕ) : (p.stab m).map f = (p.map f).stab m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine Eq.trans ?_ (congrArg (fun q => q.stab 1) ih)
    exact congrArg (fun q => ((p.map f).stab (m + 1)).withLoop q) (GenLoop.ext _ _ fun t =>
      f.σ _ _ _)

/-- Permutations of the level of a composite. -/
theorem map_perm (f : X ⟶ Y) (p : LoopRep X k) (g : Equiv.Perm (Fin p.level)) :
    (p.perm g).map f = (p.map f).perm g :=
  congrArg (fun q => (p.map f).withLoop q) (GenLoop.ext _ _ fun _ => f.act _ _ _)

/-- Composites of homotopic loops are homotopic. -/
theorem map_homotopic (f : X ⟶ Y) {p q : LoopRep X k} (h : p.Homotopic q) :
    (p.map f).Homotopic (q.map f) := by
  obtain ⟨r, ⟨H⟩, rfl⟩ := h
  exact ⟨((p.withLoop r).map f).loop, ⟨H.compContinuousMap (f.app p.level)⟩, rfl⟩

/-- The class of a composite depends on the class of the loop. -/
theorem cls_map_congr (f : X ⟶ Y) {p q : LoopRep X k} (h : p.cls = q.cls) :
    (p.map f).cls = (q.map f).cls :=
  eq_of_cls_eq (fun p => (p.map f).cls) (fun p => (congrArg cls (map_stab f p 1)).trans
    (cls_stab _ _)) (fun _ _ h => cls_eq_of_homotopic (map_homotopic f h)) h

/-- A map takes a concatenation to a concatenation. -/
theorem map_transAt (f : X ⟶ Y) (p : LoopRep X k)
    (q : GenLoop (Fin p.dim) (X.X p.level) (X.base p.level)) (i : Fin p.dim) :
    (p.withLoop (GenLoop.transAt i p.loop q)).map f = (p.map f).withLoop
      (GenLoop.transAt i (p.map f).loop ((p.withLoop q).map f).loop) := by
  refine congrArg (fun q => (p.map f).withLoop q) (GenLoop.ext _ _ fun t => ?_)
  change f.app _ (GenLoop.transAt i p.loop q t) = _
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs with h
  · exact (if_pos h).symm
  · exact (if_neg h).symm

end LoopRep

/-- **The homomorphism of naive homotopy groups** that a map of symmetric spectra induces. -/
def naiveMap (f : X ⟶ Y) (k : ℤ) : X.naiveHomotopyGroup k →+ Y.naiveHomotopyGroup k :=
  AddMonoidHom.mk' (fun x => ((LoopRep.exists_cls_eq x).choose.map f).cls) fun x y => by
    have key (p : LoopRep X k) : ((LoopRep.exists_cls_eq p.cls).choose.map f).cls =
        (p.map f).cls :=
      LoopRep.cls_map_congr f (LoopRep.exists_cls_eq p.cls).choose_spec.2.2
    obtain ⟨p, q, hp, rfl, rfl⟩ := LoopRep.exists_cls_eq_pair x y
    let i : Fin p.dim := ⟨0, by omega⟩
    rw [← p.cls_transAt q i, key, key, key, LoopRep.map_transAt]
    exact (p.map f).cls_transAt _ i

/-- The induced homomorphism takes the class of a loop to that of the composite. -/
theorem naiveMap_cls (f : X ⟶ Y) (p : LoopRep X k) : naiveMap f k p.cls = (p.map f).cls :=
  LoopRep.cls_map_congr f (LoopRep.exists_cls_eq p.cls).choose_spec.2.2

/-- The identity induces the identity. -/
theorem naiveMap_id (x : X.naiveHomotopyGroup k) : naiveMap (𝟙 X) k x = x := by
  obtain ⟨p, -, -, rfl⟩ := LoopRep.exists_cls_eq x
  exact naiveMap_cls (𝟙 X) p

/-- A composite induces the composite. -/
theorem naiveMap_comp (f : X ⟶ Y) (g : Y ⟶ W) (x : X.naiveHomotopyGroup k) :
    naiveMap (f ≫ g) k x = naiveMap g k (naiveMap f k x) := by
  obtain ⟨p, -, -, rfl⟩ := LoopRep.exists_cls_eq x
  rw [naiveMap_cls, naiveMap_cls, naiveMap_cls]
  rfl

/-- Induced homomorphisms respect the action of the injection monoid. -/
theorem naiveMap_injectionRep (f : X ⟶ Y) (g : InjectionMonoid) (x : X.naiveHomotopyGroup k) :
    naiveMap f k (injectionRep X k g x) = injectionRep Y k g (naiveMap f k x) := by
  obtain ⟨p, -, -, rfl⟩ := LoopRep.exists_cls_eq x
  obtain ⟨m, c, hc⟩ := LoopRep.exists_agrees g p.level
  have hc' (j : Fin p.level) : (c (Fin.castAdd m j) : ℕ) = g.1 j := hc _ j.2
  have h (q : LoopRep Y k) (h : q = (p.map f).stab m) (c' : Equiv.Perm (Fin q.level))
      (h' : c' ≍ c) : (q.perm c').cls = (((p.map f).stab m).perm c).cls := by
    subst h
    rw [eq_of_heq h']
  rw [injectionRep_cls g p m c hc', map_zsmul, naiveMap_cls, naiveMap_cls]
  refine (congrArg (fun y => ((Equiv.Perm.sign c : ℤˣ) : ℤ) • y) ?_).trans
    (injectionRep_cls g (p.map f) m c hc').symm
  exact (congrArg LoopRep.cls (LoopRep.map_perm f (p.stab m) c)).trans
    (h _ (LoopRep.map_stab f p m) c HEq.rfl)

namespace Multimorphism

variable {r : ℕ} {X : Fin r → SymmetricSpectrum.{u}} {Z Z' : SymmetricSpectrum.{u}}

/-- **Naturality of the pairing.** -/
theorem comp_pairing (b : Multimorphism X Z) (f : Z ⟶ Z') (φ : ℕ × Fin r ↪ ℕ) {k : Fin r → ℤ}
    (x : ∀ i, (X i).naiveHomotopyGroup (k i)) :
    (b.comp f).pairing φ k x = naiveMap f _ (b.pairing φ k x) := by
  obtain ⟨p, rfl⟩ := exists_cls_eq_family x
  obtain ⟨g, hg⟩ := exists_admissible φ fun i => (p i).level
  rw [pairing_cls _ φ p g hg, pairing_cls _ φ p g hg, map_zsmul, naiveMap_injectionRep,
    naiveMap_cls]
  rfl

end Multimorphism

end ComplementaryLemmas
