/-
Existence of coherent families of collections of little boxes.
-/
import Canon.Burnside.SpatialRefinement
import Canon.Lemmas.BoxMap.Continuity
import Canon.Lemmas.BoxMap.Faces
import Canon.Lemmas.Burnside.IdentityBoxes

/-!
# Existence of coherent families of little boxes

Let `F` be a strictly unitary lax 2-functor from a category `C` to the Burnside category, and
assume that the sequences of composable non-identity morphisms of `C` have length at most `m`.
For `k ≥ m` there is a coherent family of collections of `k`-dimensional little boxes on all
these sequences. It is built by induction on the length: for a sequence of `n + 1` morphisms
the family is prescribed on the boundary of the cube `[0, 1]^n` of parameters by the shorter
sequences, the prescriptions on the faces agree, and the family extends over the cube because
`n < k`.

## Main results

* `Burnside.exists_coherent`: a coherent family on the chains of length at most `m` exists.
-/

universe v₁ u₁ u

open CategoryTheory Bicategory BoxMap HomotopyCoherentDiagram

namespace Burnside

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} {k n : ℕ}

theorem continuous_shift (a : ℕ) : Continuous (shift a) :=
  continuous_pi fun _ => continuous_apply _

theorem continuous_skip (a : ℕ) : Continuous (HomotopyCoherentDiagram.skip a) := by
  refine continuous_pi fun j => ?_
  by_cases h : j < a
  · simp only [HomotopyCoherentDiagram.skip, if_pos h]
    exact continuous_apply _
  · simp only [HomotopyCoherentDiagram.skip, if_neg h]
    exact continuous_apply _

/-- For a coherent family on the chains of length at most `n` and a sequence `P` of `n + 1`
composable non-identity morphisms, a continuous family of collections of little boxes on the
cube `[0, 1]^n` takes the values prescribed for `P` by the rules for a parameter `0` and for a
parameter `1`, if `n < k`. -/
theorem exists_top_face {m : ℕ} (hC : ChainLengthLE C m) {E : BoxFamily F k n}
    (hE : Coherent F k E) (hk : n < k) {x z : C} (P : Quiver.Path x z) (hP : NoIdentity P)
    (hlen : P.length = n + 1) :
    ∃ G : C(Fin n → unitInterval, Config k (F.map (composePath P).toLoc).source),
      ∀ s e, Face0 E P (extendSeq s) e ∨ Face1 E P (extendSeq s) e → G s = e := by
  have := (F.map (composePath P).toLoc).finite
  have hφ : ∀ (j : Fin n) (b : Bool),
      ∃ φ : (Fin n → unitInterval) → Config k (F.map (composePath P).toLoc).source,
        Continuous φ ∧ ∀ s, s j = (bif b then 1 else 0) →
          Face0 E P (extendSeq s) (φ s) ∨ Face1 E P (extendSeq s) (φ s) := by
    intro j b
    have hj := j.2
    cases b
    · obtain ⟨y, p, q, hpq, hpl⟩ := P.exists_eq_comp_of_le_length (n := j + 1) (by omega)
      have hql : p.length + q.length = n + 1 := by
        rw [← Quiver.Path.length_comp, ← hpq, hlen]
      have hNo := (noIdentity_comp p q).1 (hpq ▸ hP)
      have hp : IsChain n p := ⟨hNo.1, by omega, by omega⟩
      have hq : IsChain n q := ⟨hNo.2, by omega, by omega⟩
      refine ⟨fun s => relabel (compHom F (composePath p) (composePath q) (composePath P)
        (composePath_eq_of_eq_comp hpq))
        (boxComp (E q hq (shift p.length (extendSeq s))) (E p hp (extendSeq s))), ?_, ?_⟩
      · exact (continuous_relabel _).comp (continuous_boxComp.comp
          (((hE.continuous q hq).comp ((continuous_shift _).comp continuous_extendSeq)).prodMk
            ((hE.continuous p hp).comp continuous_extendSeq)))
      · intro s hs
        refine Or.inl ⟨y, p, q, hp, hq, hpq, ?_, rfl⟩
        rw [hpl, Nat.add_sub_cancel, extendSeq_of_lt s j.2]
        exact hs
    · obtain ⟨a, b, c, p, f, g, q, hpq, hpl⟩ :=
        Quiver.Path.exists_eq_cons_comp_toPath_comp P j (by omega)
      have hl := congrArg Quiver.Path.length hpq
      simp only [Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_toPath]
        at hl
      have hP' : IsChain n ((p.cons (f ≫ g)).comp q) := by
        refine ⟨hC.noIdentity_contract p f g q (hpq ▸ hP), ?_, ?_⟩
        · simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]
          omega
        · simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]
          omega
      refine ⟨fun s => relabel (castHom F (composePath_eq_of_eq_contract hpq))
        (E _ hP' (HomotopyCoherentDiagram.skip p.length (extendSeq s))), ?_, ?_⟩
      · exact (continuous_relabel _).comp
          ((hE.continuous _ hP').comp ((continuous_skip _).comp continuous_extendSeq))
      · intro s hs
        refine Or.inr ⟨a, b, c, p, f, g, q, hP', hpq, ?_, rfl⟩
        rw [hpl, extendSeq_of_lt s j.2]
        exact hs
  choose φ hφc hφR using hφ
  refine Config.exists_of_faces hk _
    (fun s e => Face0 E P (extendSeq s) e ∨ Face1 E P (extendSeq s) e)
    (fun s e e' h h' => face_unique hC hE P _ e e' h h') ?_ φ hφc hφR
  rintro s e (⟨y, p, q, hp, hq, h, ht, -⟩ | ⟨a, b, c, p, f, g, q, hP', h, ht, -⟩)
  · have hl := congrArg Quiver.Path.length h
    rw [Quiver.Path.length_comp, hlen] at hl
    have hlt : p.length - 1 < n := by
      have := hp.2.1
      have := hq.2.1
      omega
    rw [extendSeq_of_lt s hlt] at ht
    exact ⟨⟨p.length - 1, hlt⟩, Or.inl ht⟩
  · have hl := congrArg Quiver.Path.length h
    simp only [Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_toPath]
      at hl
    have hlt : p.length < n := by omega
    rw [extendSeq_of_lt s hlt] at ht
    exact ⟨⟨p.length, hlt⟩, Or.inr ht⟩

theorem IsChain.of_le {x y : C} {p : Quiver.Path x y} (h : IsChain (n + 1) p)
    (hn : p.length ≤ n) : IsChain n p :=
  ⟨h.1, h.2.1, hn⟩

/-- A coherent family on the chains of length at most `n` extends to a coherent family on the
chains of length at most `n + 1`, if `n < k`. -/
theorem exists_coherent_succ {m : ℕ} (hC : ChainLengthLE C m) (hk : n < k)
    (E : BoxFamily F k n) (hE : Coherent F k E) :
    ∃ E' : BoxFamily F k (n + 1), Coherent F k E' ∧
      ∀ ⦃x z : C⦄ (P : Quiver.Path x z) (hP : IsChain (n + 1) P) (hn : P.length ≤ n)
        (t : ℕ → unitInterval), E' P hP t = E P (hP.of_le hn) t := by
  classical
  have hG : ∀ ⦃x z : C⦄ (P : Quiver.Path x z), IsChain (n + 1) P → ¬ P.length ≤ n →
      ∃ G : C(Fin n → unitInterval, Config k (F.map (composePath P).toLoc).source),
        ∀ s e, Face0 E P (extendSeq s) e ∨ Face1 E P (extendSeq s) e → G s = e :=
    fun x z P hP hn => exists_top_face hC hE hk P hP.1 (by have := hP.2.2; omega)
  let E' : BoxFamily F k (n + 1) := fun x z P hP t =>
    if hn : P.length ≤ n then E P (hP.of_le hn) t
    else Classical.choose (hG P hP hn) fun j : Fin n => t j
  have hlow : ∀ ⦃x z : C⦄ (P : Quiver.Path x z) (hP : IsChain (n + 1) P) (hn : P.length ≤ n)
      (t : ℕ → unitInterval), E' P hP t = E P (hP.of_le hn) t :=
    fun x z P hP hn t => dif_pos hn
  have htop : ∀ ⦃x z : C⦄ (P : Quiver.Path x z) (hP : IsChain (n + 1) P) (hn : ¬ P.length ≤ n)
      (t : ℕ → unitInterval), E' P hP t = Classical.choose (hG P hP hn) fun j : Fin n => t j :=
    fun x z P hP hn t => dif_neg hn
  have hspec : ∀ ⦃x z : C⦄ (P : Quiver.Path x z) (hP : IsChain (n + 1) P) (hn : ¬ P.length ≤ n)
      (s : Fin n → unitInterval) (e : Config k (F.map (composePath P).toLoc).source),
      Face0 E P (extendSeq s) e ∨ Face1 E P (extendSeq s) e →
        Classical.choose (hG P hP hn) s = e :=
    fun x z P hP hn => Classical.choose_spec (hG P hP hn)
  refine ⟨E', ⟨?_, ?_, ?_, ?_⟩, hlow⟩
  · intro x y p hp
    by_cases hn : p.length ≤ n
    · have hfun : E' p hp = E p (hp.of_le hn) := funext fun t => hlow p hp hn t
      rw [hfun]
      exact hE.continuous _ _
    · have hfun : E' p hp = fun t => Classical.choose (hG p hp hn) fun j : Fin n => t j :=
        funext fun t => htop p hp hn t
      rw [hfun]
      exact (ContinuousMap.continuous _).comp (continuous_pi fun j => continuous_apply _)
  · intro x y p hp t t' htt'
    by_cases hn : p.length ≤ n
    · rw [hlow p hp hn, hlow p hp hn]
      exact hE.dep _ _ t t' htt'
    · rw [htop p hp hn, htop p hp hn]
      congr 1
      funext j
      have := j.2
      exact htt' j (by omega)
  · rintro x z P hP t e ⟨y, p, q, hp, hq, h, ht, rfl⟩
    have hl := congrArg Quiver.Path.length h
    rw [Quiver.Path.length_comp] at hl
    have hpn : p.length ≤ n := by
      have := hq.2.1
      have := hP.2.2
      omega
    have hqn : q.length ≤ n := by
      have := hp.2.1
      have := hP.2.2
      omega
    rw [hlow p hp hpn, hlow q hq hqn]
    by_cases hn : P.length ≤ n
    · rw [hlow P hP hn]
      exact hE.zero' P p q _ _ _ h t ht
    · have hPl : P.length = n + 1 := by
        have := hP.2.2
        omega
      have hpos := hp.2.1
      have hqos := hq.2.1
      have ht₁ : extendSeq (fun j : Fin n => t j) (p.length - 1) = 0 := by
        rw [extendSeq_restrict t (by omega)]
        exact ht
      rw [htop P hP hn, hspec P hP hn (fun j : Fin n => t j) _
        (Or.inl ⟨y, p, q, (hp.of_le hpn), (hq.of_le hqn), h, ht₁, rfl⟩),
        hE.dep q _ (shift p.length (extendSeq fun j : Fin n => t j)) (shift p.length t)
          (fun j hj => extendSeq_restrict t (by omega)),
        hE.dep p _ (extendSeq fun j : Fin n => t j) t
          (fun j hj => extendSeq_restrict t (by omega))]
  · rintro w z' P hP t e ⟨x, y, z, p, f, g, q, hP', h, ht, rfl⟩
    have hl := congrArg Quiver.Path.length h
    simp only [Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_toPath]
      at hl
    have hl' : ((p.cons (f ≫ g)).comp q).length = p.length + 1 + q.length := by
      simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]
    have hP'n : ((p.cons (f ≫ g)).comp q).length ≤ n := by
      have := hP.2.2
      omega
    rw [hlow _ hP' hP'n]
    by_cases hn : P.length ≤ n
    · rw [hlow P hP hn]
      exact hE.one' P p f g q _ _ h t ht
    · have hPl : P.length = n + 1 := by
        have := hP.2.2
        omega
      have ht₁ : extendSeq (fun j : Fin n => t j) p.length = 1 := by
        rw [extendSeq_restrict t (by omega)]
        exact ht
      rw [htop P hP hn, hspec P hP hn (fun j : Fin n => t j) _
        (Or.inr ⟨x, y, z, p, f, g, q, (hP'.of_le hP'n), h, ht₁, rfl⟩),
        hE.dep _ _ (HomotopyCoherentDiagram.skip p.length (extendSeq fun j : Fin n => t j))
          (HomotopyCoherentDiagram.skip p.length t) (fun j hj => ?_)]
      by_cases hja : j < p.length
      · rw [skip_of_lt _ hja, skip_of_lt _ hja]
        exact extendSeq_restrict t (by omega)
      · rw [skip_of_le _ (not_lt.1 hja), skip_of_le _ (not_lt.1 hja)]
        exact extendSeq_restrict t (by omega)

/-- **Existence of coherent families.** If the sequences of composable non-identity morphisms
of `C` have length at most `m` and `m ≤ k`, there is a coherent family of collections of
`k`-dimensional little boxes on the chains of length at most `n`, for every `n ≤ m`. -/
theorem exists_coherent {m : ℕ} (hC : ChainLengthLE C m) (hk : m ≤ k) :
    ∀ n, n ≤ m → ∃ E : BoxFamily F k n, Coherent F k E
  | 0, _ =>
    ⟨fun _ _ p hp _ => absurd hp.2.1 (by have := hp.2.2; omega),
      ⟨fun _ _ p hp => absurd hp.2.1 (by have := hp.2.2; omega),
        fun _ _ p hp => absurd hp.2.1 (by have := hp.2.2; omega),
        fun _ _ p hp => absurd hp.2.1 (by have := hp.2.2; omega),
        fun _ _ p hp => absurd hp.2.1 (by have := hp.2.2; omega)⟩⟩
  | n + 1, hn => by
    obtain ⟨E, hE⟩ := exists_coherent hC hk n (by omega)
    obtain ⟨E', hE', -⟩ := exists_coherent_succ hC (by omega) E hE
    exact ⟨E', hE'⟩

/-- A coherent family on the chains of length at most `n₀` extends to a coherent family on the
chains of length at most `n`, for `n₀ ≤ n ≤ k`. -/
theorem exists_coherent_extend {m : ℕ} (hC : ChainLengthLE C m) {n₀ : ℕ}
    (E₀ : BoxFamily F k n₀) (hE₀ : Coherent F k E₀) :
    ∀ n, n₀ ≤ n → n ≤ k → ∃ E : BoxFamily F k n, Coherent F k E ∧
      ∀ ⦃x z : C⦄ (P : Quiver.Path x z) (hP : IsChain n P) (h₀ : P.length ≤ n₀)
        (t : ℕ → unitInterval), E P hP t = E₀ P ⟨hP.1, hP.2.1, h₀⟩ t
  | 0, h0, _ => by
    obtain rfl : n₀ = 0 := Nat.le_zero.1 h0
    exact ⟨E₀, hE₀, fun _ _ _ _ _ _ => rfl⟩
  | n + 1, hn, hk => by
    by_cases h : n₀ = n + 1
    · subst h
      exact ⟨E₀, hE₀, fun _ _ _ _ _ _ => rfl⟩
    · obtain ⟨E, hE, hlow⟩ := exists_coherent_extend hC E₀ hE₀ n (by omega) (by omega)
      obtain ⟨E', hE', hlow'⟩ := exists_coherent_succ hC (by omega) E hE
      refine ⟨E', hE', fun x z P hP h₀ t => ?_⟩
      rw [hlow' P hP (by omega) t, hlow P _ h₀ t]

/-- The maps of a sequence of composable morphisms in a spatial refinement are the disjoint
box maps of a continuous family of collections of little boxes for the correspondence of the
composite. -/
theorem SpatialRefinement.refines (R : SpatialRefinement F k) {x y : C} (p : Quiver.Path x y) :
    ∃ e : C(Fin (p.length - 1) → unitInterval, Config k (F.map (composePath p).toLoc).source),
      ∀ t a, R.diagram.map p (t, a) =
        induced (F.map (composePath p).toLoc).source (F.map (composePath p).toLoc).target
          (e t) a :=
  ⟨R.boxes p, R.map_eq p⟩

/-- **Spatial refinements from coherent families.** Let `C` be a category in which the
sequences of composable non-identity morphisms have length at most `m`. A coherent family `E`
of collections of `k`-dimensional little boxes on these sequences gives a `k`-dimensional
spatial refinement whose collections of little boxes on these sequences are those of `E`. -/
theorem exists_spatialRefinement_of_coherent {m : ℕ} (hC : ChainLengthLE C m)
    {E : BoxFamily F k m} (hE : Coherent F k E) :
    ∃ R : SpatialRefinement F k, ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (hc : IsChain m p)
      (t : ℕ → unitInterval), R.boxes p (fun j => t j) = E p hc t := by
  obtain ⟨D, B, hmap, hB, hnil, h0, h1, hfirst, hmiddle, hlast⟩ :=
    exists_diagram_boxes_of_coherent_all hC hE
  exact ⟨⟨D, B, fun p t a => hmap p t a, hnil, fun p f g q t => h0 p f g q t,
    fun p f g q t => h1 p f g q t, fun q t => hfirst q t, fun p q t => hmiddle p q t,
    fun p t => hlast p t⟩, hB⟩

/-- **Existence of spatial refinements.** Let `C` be a category in which the sequences of
composable non-identity morphisms have length at most `m`, and let `F` be a strictly unitary
lax 2-functor from `C` to the Burnside category. For every `k ≥ m` there is a `k`-dimensional
spatial refinement of `F`. -/
theorem nonempty_spatialRefinement {m : ℕ} (hC : ChainLengthLE C m)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}) (k : ℕ) (hk : m ≤ k) :
    Nonempty (SpatialRefinement F k) := by
  obtain ⟨E, hE⟩ := exists_coherent (F := F) hC hk m le_rfl
  obtain ⟨R, -⟩ := exists_spatialRefinement_of_coherent hC hE
  exact ⟨R⟩

/-- **Spatial refinements with prescribed maps on the morphisms.** Let `C` be a category in
which the sequences of composable non-identity morphisms have length at most `m`, with
`1 ≤ m ≤ k`. For any choice `e` of a collection of `k`-dimensional little boxes for every
sequence that consists of one non-identity morphism, there is a `k`-dimensional spatial
refinement whose maps on these sequences are the disjoint box maps of the chosen collections:
this is the freedom of choice in the first step of the construction. -/
theorem exists_spatialRefinement_of_config {m : ℕ} (hC : ChainLengthLE C m) (hm : 1 ≤ m)
    (hk : m ≤ k)
    (e : ∀ ⦃x y : C⦄ (p : Quiver.Path x y), IsChain 1 p →
      Config k (F.map (composePath p).toLoc).source) :
    ∃ R : SpatialRefinement F k, ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (hp : IsChain 1 p)
      (t : Fin (p.length - 1) → unitInterval) (a : Wedge (F.obj ⟨x⟩).carrier k),
      R.diagram.map p (t, a) =
        induced (F.map (composePath p).toLoc).source (F.map (composePath p).toLoc).target
          (e p hp) a := by
  have hE₁ : Coherent F k (fun _ _ p hp _ => e p hp : BoxFamily F k 1) := by
    refine ⟨fun _ _ _ _ => continuous_const, fun _ _ _ _ _ _ _ => rfl, ?_, ?_⟩
    · rintro x z P hP t e' ⟨y, p, q, hp, hq, h, -, -⟩
      have hl := congrArg Quiver.Path.length h
      rw [Quiver.Path.length_comp] at hl
      have := hp.2.1
      have := hq.2.1
      have := hP.2.2
      omega
    · rintro w z' P hP t e' ⟨x, y, z, p, f, g, q, -, h, -, -⟩
      have hl := congrArg Quiver.Path.length h
      simp only [Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_toPath]
        at hl
      have := hP.2.2
      omega
  obtain ⟨E, hE, hlow⟩ := exists_coherent_extend hC _ hE₁ m hm hk
  obtain ⟨R, hR⟩ := exists_spatialRefinement_of_coherent hC hE
  refine ⟨R, fun x y p hp t a => ?_⟩
  have h := hR p ⟨hp.1, hp.2.1, hp.2.2.trans hm⟩ (extendSeq t)
  have hfun : (fun j : Fin (p.length - 1) => extendSeq t j) = t :=
    funext fun j => extendSeq_of_lt t j.2
  rw [hfun, hlow p ⟨hp.1, hp.2.1, hp.2.2.trans hm⟩ hp.2.2 (extendSeq t)] at h
  rw [R.map_eq p t a, h]

end Burnside
