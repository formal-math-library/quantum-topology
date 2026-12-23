import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic.Sanity
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.RingTheory.PowerSeries.Basic

universe u

open scoped BigOperators Topology
open EInfinityRingSpace

namespace HT.Witnesses.AlgebraicTopology.Spectrum.EInfinityRing.Adic

/-- Composition of tuples in a monoid, `γ(c; d)⟨i, l⟩ = cᵢ * (dᵢ)ₗ`. -/
def tupleComp {M : Type} [Monoid M] {k : ℕ} (js : Fin k → ℕ) (c : Fin k → M)
    (d : ∀ i, Fin (js i) → M) : Fin (∑ i, js i) → M :=
  (fun y : Σ i, Fin (js i) => c y.1 * d y.1 y.2) ∘ finSigmaFinEquiv.symm

theorem tupleComp_apply {M : Type} [Monoid M] {k : ℕ} (js : Fin k → ℕ) (c : Fin k → M)
    (d : ∀ i, Fin (js i) → M) (i : Fin k) (l : Fin (js i)) :
    tupleComp js c d (finSigmaFinEquiv ⟨i, l⟩) = c i * d i l := by
  show (fun y : Σ i, Fin (js i) => c y.1 * d y.1 y.2)
    (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, l⟩)) = _
  rw [Equiv.symm_apply_apply]

/-- The operad of `k`-tuples in a monoid `M` satisfying `S`, `γ(c; d)⟨i, l⟩ = cᵢ (dᵢ)ₗ`,
`Σₖ` acting by reindexing, each `C(k)` indiscrete. -/
def tupleOperad (M : Type) [Monoid M] (S : ∀ k, (Fin k → M) → Prop) (h0 : S 0 Fin.elim0)
    (h1 : S 1 fun _ => 1) (hr : ∀ {m n} (e : Fin m ≃ Fin n) c, S m c → S n (c ∘ e.symm))
    (hc : ∀ {k} (js : Fin k → ℕ) (c : Fin k → M) (d : ∀ i, Fin (js i) → M), S k c →
      (∀ i, S (js i) (d i)) → S _ (tupleComp js c d)) : Operad.{0} where
  ops k := {c : Fin k → M // S k c}
  top _ := ⊤
  uniqueZero := ⟨⟨⟨Fin.elim0, h0⟩⟩, fun c => Subtype.ext (funext fun i => i.elim0)⟩
  one := ⟨fun _ => 1, h1⟩
  relabel e c := ⟨c.1 ∘ e.symm, hr e c.1 c.2⟩
  comp js c d := ⟨tupleComp js c.1 fun i => (d i).1, hc js c.1 _ c.2 fun i => (d i).2⟩
  continuous_relabel _ := continuous_top
  continuous_comp _ := continuous_top
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  one_comp c := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext l
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.uniqueSigma_symm_apply,
      tupleComp_apply, one_mul]
  comp_one c := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext i
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.sigmaUnique_symm_apply,
      tupleComp_apply, mul_one]
  comp_assoc js ls c d e := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext x
    obtain ⟨⟨i, y⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    obtain ⟨⟨l, r⟩, rfl⟩ := finSigmaFinEquiv.surjective y
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.sigmaCongrRight_apply, Equiv.sigmaAssoc, Equiv.coe_fn_symm_mk,
      Equiv.sigmaCongrLeft_apply, tupleComp_apply, mul_assoc]
  comp_relabel_left e js c d := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext x
    obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    repeat (first | rw [Equiv.symm_apply_apply] | rw [Equiv.sigmaCongrLeft_apply])
    simp only [tupleComp_apply, Function.comp_apply, Equiv.symm_apply_apply]
  comp_relabel_right js js' τ c d := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext x
    obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.sigmaCongrRight_apply, tupleComp_apply, Equiv.symm_apply_apply]

/-- A `tupleOperad` with a free `Σₖ`-action and every `C(k)` nonempty is not `E∞`:
`C(2)` is indiscrete with at least two points, hence not Hausdorff. -/
theorem tupleOperad_not_isEInfinity (M : Type) [Monoid M] (S : ∀ k, (Fin k → M) → Prop) h0 h1 hr hc
    (hfree : ∀ k (s : Equiv.Perm (Fin k)) (c : Fin k → M), S k c → c ∘ s.symm = c → s = 1)
    (hpt : ∀ k, ∃ c, S k c) : ¬ (tupleOperad M S h0 h1 hr hc).IsEInfinity := by
  rintro ⟨_, _, hT⟩
  obtain ⟨c, hS⟩ := hpt 2
  obtain ⟨s, hs⟩ : ∃ s : Equiv.Perm (Fin 2), s ≠ 1 := ⟨Equiv.swap 0 1, by decide⟩
  have hne : (⟨c ∘ s.symm, hr s c hS⟩ : (tupleOperad M S h0 h1 hr hc).ops 2) ≠ ⟨c, hS⟩ :=
    fun h => hs (hfree 2 s c hS (congrArg Subtype.val h))
  obtain ⟨u, v, hu, _, hxu, hyv, huv⟩ := (hT 2).t2 hne
  rcases (TopologicalSpace.isOpen_top_iff u).1 hu with h | h
  · rw [h] at hxu
    exact hxu
  · exact Set.disjoint_left.1 huv (Set.eq_univ_iff_forall.1 h _) hyv

/-- The space `ℕ^(List ℕ)` of labelled trees, the set the additive operad acts on. -/
abbrev Tree : Type := List ℕ → ℕ

open Classical in
/-- `graft p φ` applies `φ` to the subtree at the address `p` and fixes the rest. -/
noncomputable def graft (p : List ℕ) (φ : Function.End Tree) : Function.End Tree := fun v l =>
  if p <+: l then φ (fun r => v (p ++ r)) (l.drop p.length) else v l

theorem graft_append_apply (p r : List ℕ) (φ : Function.End Tree) (v : Tree) :
    graft p φ v (p ++ r) = φ (fun r => v (p ++ r)) r := by
  simp [graft, List.prefix_append]

theorem graft_of_not (p l : List ℕ) (h : ¬ p <+: l) (φ : Function.End Tree) (v : Tree) :
    graft p φ v l = v l := by
  simp [graft, h]

theorem graft_sub (p : List ℕ) (φ : Function.End Tree) (v : Tree) :
    (fun r => graft p φ v (p ++ r)) = φ (fun r => v (p ++ r)) :=
  funext fun r => graft_append_apply p r φ v

theorem graft_nil (φ : Function.End Tree) : graft [] φ = φ := by
  funext v l; simp [graft]

theorem graft_one (p : List ℕ) : graft p 1 = 1 := by
  funext v l
  by_cases h : p <+: l
  · obtain ⟨r, rfl⟩ := h; exact graft_append_apply p r 1 v
  · exact graft_of_not p l h 1 v

theorem graft_mul (p : List ℕ) (φ ψ : Function.End Tree) :
    graft p (φ * ψ) = graft p φ * graft p ψ := by
  funext v l
  show _ = graft p φ (graft p ψ v) l
  by_cases h : p <+: l
  · obtain ⟨r, rfl⟩ := h
    rw [graft_append_apply, graft_append_apply, graft_sub]; rfl
  · rw [graft_of_not p l h, graft_of_not p l h, graft_of_not p l h]

theorem graft_append (p q : List ℕ) (φ : Function.End Tree) :
    graft (p ++ q) φ = graft p (graft q φ) := by
  funext v l
  by_cases h : p <+: l
  · obtain ⟨r, rfl⟩ := h
    rw [graft_append_apply]
    by_cases h' : q <+: r
    · obtain ⟨s, rfl⟩ := h'
      rw [graft_append_apply, ← List.append_assoc, graft_append_apply]
      simp only [List.append_assoc]
    · rw [graft_of_not q r h', graft_of_not]
      rwa [List.prefix_append_right_inj]
  · rw [graft_of_not p l h, graft_of_not]
    exact fun h' => h ((List.prefix_append p q).trans h')

theorem not_prefix_of_incomparable {p q l : List ℕ} (hpq : ¬ p <+: q) (hqp : ¬ q <+: p)
    (hp : p <+: l) : ¬ q <+: l := fun hq =>
  (List.prefix_or_prefix_of_prefix hp hq).elim hpq hqp

theorem graft_comm (p q : List ℕ) (hpq : ¬ p <+: q) (hqp : ¬ q <+: p)
    (φ ψ : Function.End Tree) : graft p φ * graft q ψ = graft q ψ * graft p φ := by
  have sub : ∀ {p q : List ℕ}, ¬ p <+: q → ¬ q <+: p → ∀ (ψ : Function.End Tree) v,
      (fun r => graft q ψ v (p ++ r)) = fun r => v (p ++ r) := fun hpq hqp ψ v =>
    funext fun r => graft_of_not _ _ (not_prefix_of_incomparable hpq hqp
      (List.prefix_append _ r)) ψ v
  funext v l
  show graft p φ (graft q ψ v) l = graft q ψ (graft p φ v) l
  by_cases hp : p <+: l
  · have hq := not_prefix_of_incomparable hpq hqp hp
    obtain ⟨r, rfl⟩ := hp
    rw [graft_append_apply, graft_of_not _ _ hq, graft_append_apply, sub hpq hqp]
  · by_cases hq : q <+: l
    · obtain ⟨r, rfl⟩ := hq
      rw [graft_of_not _ _ hp, graft_append_apply, graft_append_apply, sub hqp hpq]
    · rw [graft_of_not _ _ hp, graft_of_not _ _ hq, graft_of_not _ _ hq, graft_of_not _ _ hp]

theorem graft_injective (p : List ℕ) {k : ℕ} (c : Fin k → Function.End Tree)
    (hc : Function.Injective fun x : Fin k × Tree => c x.1 x.2) :
    Function.Injective fun x : Fin k × Tree => graft p (c x.1) x.2 := by
  rintro ⟨a, v⟩ ⟨a', v'⟩ h
  have h' : graft p (c a) v = graft p (c a') v' := h
  have h1 : c a (fun r => v (p ++ r)) = c a' (fun r => v' (p ++ r)) := by
    rw [← graft_sub p (c a) v, ← graft_sub p (c a') v', h']
  obtain ⟨rfl, h2⟩ := Prod.mk.inj (hc (a₁ := (a, _)) (a₂ := (a', _)) h1)
  refine Prod.ext rfl (funext fun l => ?_)
  by_cases hp : p <+: l
  · obtain ⟨r, rfl⟩ := hp; exact congrFun h2 r
  · have := congrFun h' l
    rwa [graft_of_not p l hp, graft_of_not p l hp] at this

/-- The additive operad, jointly injective `k`-tuples of self-maps of `Tree`
(`Tree^{⊔k} ↪ Tree`), indiscrete. -/
noncomputable def treeOperad : Operad.{0} :=
  tupleOperad (Function.End Tree) (fun k c => Function.Injective fun x : Fin k × Tree => c x.1 x.2)
    (fun x _ _ => x.1.elim0)
    (fun x y h => Prod.ext (Subsingleton.elim _ _) h)
    (fun e c hc x y h => by
      have := hc (a₁ := (e.symm x.1, x.2)) (a₂ := (e.symm y.1, y.2)) h
      exact Prod.ext (e.symm.injective (Prod.mk.inj this).1) (Prod.mk.inj this).2)
    (fun js c d hc hd x y h => by
      obtain ⟨⟨i, l⟩, hx⟩ := finSigmaFinEquiv.surjective x.1
      obtain ⟨⟨i', l'⟩, hy⟩ := finSigmaFinEquiv.surjective y.1
      obtain ⟨x1, v⟩ := x; obtain ⟨y1, w⟩ := y
      dsimp only at hx hy h; subst hx hy
      rw [tupleComp_apply, tupleComp_apply] at h
      obtain ⟨rfl, h'⟩ := Prod.mk.inj (hc (a₁ := (i, d i l v)) (a₂ := (i', d i' l' w)) h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hd i (a₁ := (l, v)) (a₂ := (l', w)) h')
      rfl)

/-- The multiplicative operad, `k`-tuples of pairwise prefix-incomparable addresses in
`FreeMonoid ℕ`, indiscrete. -/
def addressOperad : Operad.{0} :=
  tupleOperad (FreeMonoid ℕ)
    (fun k g => ∀ i i' : Fin k, i ≠ i' → ¬ (g i).toList <+: (g i').toList)
    (fun i => i.elim0)
    (fun i i' h => (h (Subsingleton.elim _ _)).elim)
    (fun e g hg i i' h => hg _ _ (e.symm.injective.ne h))
    (fun js g h hg hh x y hxy => by
      obtain ⟨⟨a, b⟩, rfl⟩ := finSigmaFinEquiv.surjective x
      obtain ⟨⟨a', b'⟩, rfl⟩ := finSigmaFinEquiv.surjective y
      rw [tupleComp_apply, tupleComp_apply, FreeMonoid.toList_mul, FreeMonoid.toList_mul]
      intro hp
      by_cases ha : a = a'
      · subst ha
        refine hh a b b' (fun hb => hxy (by rw [hb])) ?_
        exact (List.prefix_append_right_inj _).1 hp
      · exact (List.prefix_or_prefix_of_prefix (List.prefix_append _ _)
          (((List.prefix_append _ _).trans hp))).elim (hg a' a (Ne.symm ha)) (hg a a' ha))

theorem treeOperad_comp {k : ℕ} (js : Fin k → ℕ) (c : treeOperad.ops k)
    (d : ∀ i, treeOperad.ops (js i)) :
    (treeOperad.comp js c d).1 = tupleComp js c.1 fun i => (d i).1 := rfl

theorem treeOperad_relabel {m n : ℕ} (e : Fin m ≃ Fin n) (c : treeOperad.ops m) :
    (treeOperad.relabel e c).1 = c.1 ∘ e.symm := rfl

theorem addressOperad_comp {k : ℕ} (js : Fin k → ℕ) (g : addressOperad.ops k)
    (h : ∀ i, addressOperad.ops (js i)) :
    (addressOperad.comp js g h).1 = tupleComp js g.1 fun i => (h i).1 := rfl

/- `treeOperad` and `addressOperad` are not `E∞`, by `tupleOperad_not_isEInfinity`. The models
below are stated over an arbitrary `E∞` operad pair. -/

/-- A ring map `f : R → S` with `f(I) ⊆ J` is continuous for the `I`-adic topology on `R` and the
`J`-adic topology on `S`. -/
theorem continuous_adic {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (I : Ideal R)
    (J : Ideal S) (h : I.map f ≤ J) : @Continuous R S I.adicTopology J.adicTopology f := by
  let := I.adicTopology
  let := J.adicTopology
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine ((I.hasBasis_nhds_adic x).tendsto_iff (J.hasBasis_nhds_adic (f x))).2 fun n _ =>
    ⟨n, trivial, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨f z, ?_, (map_add f x z).symm⟩
  have hz' : f z ∈ (I ^ n).map f := Ideal.mem_map_of_mem f hz
  rw [Ideal.map_pow] at hz'
  exact Ideal.pow_right_mono h n hz'

/-- The ideal of definition `(t) ⊆ ℤ⟦t⟧`. -/
noncomputable abbrev idealT : Ideal (PowerSeries ℤ) := Ideal.span {PowerSeries.X}

-- The models below are over an arbitrary `E∞` operad pair; none is constructed in this file.
variable (pair : Operad.EInfinityPair.{0})

/-- Model: the discrete `E∞`-ring `ℤ⟦t⟧`, with the `(t)`-adic topology on `π₀ = ℤ⟦t⟧`, as an
adic `E∞`-ring. The ideal of definition `(t)` is finitely generated and nonzero. -/
noncomputable def powerSeriesRing : AdicEInfinityRing pair :=
  AdicSanity.adicOf pair (PowerSeries ℤ) idealT.adicTopology
    (AdicSanity.isAdicTopology_adicTopology idealT (Submodule.fg_span_singleton _))

/-- Non-degeneracy of `powerSeriesRing`: `t` is a nonzero element of `π₀`, and it is
topologically nilpotent (it lies in the ideal of definition). -/
theorem powerSeriesRing_nondegenerate :
    (PowerSeries.X : PowerSeries ℤ) ≠ 0 ∧
      IsTopologicallyNilpotent (show (powerSeriesRing pair).pi0.ring from PowerSeries.X) :=
  ⟨PowerSeries.X_ne_zero, @AdicSanity.isTopologicallyNilpotent_of_mem (PowerSeries ℤ) _
    idealT.adicTopology idealT ⟨Submodule.fg_span_singleton _, rfl⟩ _ (Ideal.subset_span rfl)⟩

/-- The base: the discrete `E∞`-ring `ℤ`. -/
noncomputable abbrev base : EInfinityRingSpace pair := ofCommRing pair ℤ

/-- Model: `ℤ⟦t⟧` with the `(t)`-adic topology as an adic `E∞`-algebra over `ℤ`. The structure
map `ℤ → ℤ⟦t⟧` sends an integer to the constant power series. -/
noncomputable def powerSeriesAlgebra : AdicEInfinityAlgebra (base pair) where
  toAdicEInfinityRing := powerSeriesRing pair
  unit := AdicSanity.ofRingHom PowerSeries.C

/-- The base `ℤ`, discrete (the `(0)`-adic topology), as an adic `E∞`-algebra over itself. -/
noncomputable def intAlgebra : AdicEInfinityAlgebra (base pair) where
  toAdicEInfinityRing := AdicSanity.adicOf pair ℤ (⊥ : Ideal ℤ).adicTopology
    (AdicSanity.isAdicTopology_adicTopology ⊥ (AdicSanity.fg_bot ℤ))
  unit := AdicSanity.homId (base pair)

/-- `ε ∘ η = id`: the augmentation `ℤ⟦t⟧ → ℤ` after the constant power series is the identity
of `ℤ`, as maps of `E∞`-rings. -/
theorem augmentation_comp_unit :
    (AdicSanity.ofRingHom (P := pair) (PowerSeries.constantCoeff (R := ℤ))).comp
      (powerSeriesAlgebra pair).unit = (intAlgebra pair).unit := by
  have h : ((AdicSanity.ofRingHom (P := pair) (PowerSeries.constantCoeff (R := ℤ))).comp
      (powerSeriesAlgebra pair).unit).toContinuousMap = (intAlgebra pair).unit.toContinuousMap :=
    ContinuousMap.ext fun x => PowerSeries.constantCoeff_C (R := ℤ) x
  generalize (AdicSanity.ofRingHom (P := pair) (PowerSeries.constantCoeff (R := ℤ))).comp
    (powerSeriesAlgebra pair).unit = f at h
  cases f; cases h; rfl

/-- Model: the augmentation `ε : ℤ⟦t⟧ → ℤ`, `t ↦ 0`, as a map of adic `E∞`-algebras over `ℤ`.
`π₀ε` is continuous from the `(t)`-adic to the discrete topology, since `ε(t) = 0`. The path
over `ℤ` is constant, because `ε ∘ η = id`. -/
noncomputable def augmentation : (powerSeriesAlgebra pair).Hom (intAlgebra pair) where
  toAdicHom := ⟨AdicSanity.ofRingHom PowerSeries.constantCoeff,
    continuous_adic (PowerSeries.constantCoeff (R := ℤ)) idealT ⊥ (by
      rw [Ideal.map_span, Set.image_singleton, PowerSeries.constantCoeff_X,
        Ideal.span_singleton_zero])⟩
  path := (Path.refl (intAlgebra pair).unit).cast (augmentation_comp_unit pair) rfl

/-- Non-degeneracy of `augmentation`: it is not injective on `π₀`, since it sends `t ≠ 0`
to `0`. -/
theorem augmentation_kills_X :
    (augmentation pair).toAdicHom.1.toContinuousMap (PowerSeries.X : PowerSeries ℤ) = (0 : ℤ) ∧
      (PowerSeries.X : PowerSeries ℤ) ≠ 0 :=
  ⟨PowerSeries.constantCoeff_X (R := ℤ), PowerSeries.X_ne_zero⟩

end HT.Witnesses.AlgebraicTopology.Spectrum.EInfinityRing.Adic
