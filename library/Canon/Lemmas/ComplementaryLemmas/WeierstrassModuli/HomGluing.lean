import Canon.Lemmas.ComplementaryLemmas.WeierstrassModuli.PowerGluing
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Maps of families of Weierstrass curves glue

A family of Weierstrass curves over `Spec R` is the pushout of its restrictions to the two parts of
an open cover: maps from the restrictions that agree on the intersection come from one map.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas.LineBundle

/-- A module lies in its symmetric algebra. -/
theorem ι_injective (R L : Type u) [CommRing R] [AddCommGroup L] [Module R L] :
    Function.Injective (SymmetricAlgebra.ι R L) := by
  let : Module Rᵐᵒᵖ L := Module.compHom _ ((RingHom.id R).fromOpposite mul_comm)
  have : IsCentralScalar R L := ⟨fun _ _ => rfl⟩
  intro v w h
  have h' := congrArg (SymmetricAlgebra.lift (TrivSqZeroExt.inrHom R L)) h
  rw [SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply] at h'
  exact TrivSqZeroExt.inr_injective h'

variable {R A B C E P Q N : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [AddCommGroup E] [AddCommGroup P] [AddCommGroup Q] [AddCommGroup N] [Module R E] [Module A P]
  [Module B Q] [Module C N] {x : R →+* A} {y : R →+* B} {a : A →+* C} {b : B →+* C}
  {p : E →+ P} {q : E →+ Q} {f : P →+ N} {g : Q →+ N} [Module.Invertible R E]
  [Module.Invertible C N] [Module.Invertible A P] [Module.Invertible B Q] {r s : R}
  (hrs : IsCoprime r s) (hx : letI := x.toAlgebra; IsLocalization.Away r A)
  (hy : letI := y.toAlgebra; IsLocalization.Away s B)
  (hp : ∀ c v, p (c • v) = x c • p v) (hps : Submodule.span A (Set.range p) = ⊤)
  (hq : ∀ c v, q (c • v) = y c • q v) (hqs : Submodule.span B (Set.range q) = ⊤)

include hrs hx hy hp hq

/-- A submodule that generates over both parts is everything. -/
theorem mem_of_span_eq_top (M : Submodule R E) (h₁ : Submodule.span A (p '' M) = ⊤)
    (h₂ : Submodule.span B (q '' M) = ⊤) : M = ⊤ := by
  have key {S K : Type u} [CommRing S] [AddCommGroup K] [Module S K] [Module.Invertible S K]
      {z : R →+* S} {t : R} (hz : letI := z.toAlgebra; IsLocalization.Away t S) {g : E →+ K}
      (hg : ∀ c v, g (c • v) = z c • g v) (h : Submodule.span S (g '' M) = ⊤) (e : E) :
      ∃ k : ℕ, t ^ k • e ∈ M := by
    have hgs : Submodule.span S (Set.range g) = ⊤ :=
      top_unique (h.ge.trans (Submodule.span_mono (Set.image_subset_range _ _)))
    have h' (y : K) (hy : y ∈ Submodule.span S (g '' M)) : ∃ k : ℕ, ∃ m ∈ M, g m = z t ^ k • y := by
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨m, hm, rfl⟩ := hy
        exact ⟨0, m, hm, by simp⟩
      | zero => exact ⟨0, 0, zero_mem _, by simp⟩
      | add y y' _ _ hy hy' =>
        obtain ⟨k, m, hm, hmy⟩ := hy
        obtain ⟨l, m', hm', hmy'⟩ := hy'
        refine ⟨k + l, t ^ l • m + t ^ k • m',
          add_mem (M.smul_mem _ hm) (M.smul_mem _ hm'), ?_⟩
        rw [map_add, hg, hg, hmy, hmy', smul_smul, smul_smul, map_pow, map_pow, ← pow_add,
          ← pow_add, smul_add, add_comm l k]
      | smul c y _ hy =>
        obtain ⟨k, m, hm, hmy⟩ := hy
        let := z.toAlgebra
        obtain ⟨l, d, hd⟩ := IsLocalization.Away.surj t c
        refine ⟨l + k, d • m, M.smul_mem _ hm, ?_⟩
        rw [hg, hmy, ← show _ = z d from hd, smul_smul, smul_smul]
        congr 1
        change c * z t ^ l * z t ^ k = _
        ring
    obtain ⟨k, m, hm, hme⟩ := h' (g e) (h ▸ trivial)
    obtain ⟨l, hl⟩ := (isLocalizedModule_line hz hg hgs).2 (t ^ k • e - m) (by
      rw [map_sub, hg, hme, map_pow, sub_self])
    refine ⟨l + k, ?_⟩
    rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at hl
    exact hl ▸ M.smul_mem _ hm
  refine Submodule.eq_top_iff'.2 fun e => ?_
  obtain ⟨k, hk⟩ := key hx hp h₁ e
  obtain ⟨l, hl⟩ := key hy hq h₂ e
  obtain ⟨c, d, hcd⟩ := hrs.pow (m := k) (n := l)
  rw [← one_smul R e, ← hcd, add_smul, mul_smul, mul_smul]
  exact add_mem (M.smul_mem _ hk) (M.smul_mem _ hl)

include hps hqs

/-- Elements that agree over the two parts are equal. -/
theorem eq_of_map_eq {v w : SymmetricAlgebra R E} (h₁ : map x p hp v = map x p hp w)
    (h₂ : map y q hq v = map y q hq w) : v = w := by
  obtain ⟨k, hk⟩ := exists_pow_smul_eq_zero hx hp hps (p := v - w) (by rw [map_sub, h₁, sub_self])
  obtain ⟨l, hl⟩ := exists_pow_smul_eq_zero hy hq hqs (p := v - w) (by rw [map_sub, h₂, sub_self])
  obtain ⟨c, d, hcd⟩ := hrs.pow (m := k) (n := l)
  rw [← sub_eq_zero, ← one_smul R (v - w), ← hcd, add_smul, mul_smul, mul_smul, hk, hl, smul_zero,
    smul_zero, add_zero]

/-- Curves that agree over the two parts are equal. -/
theorem curve_eq_of_map_eq {V W : WeierstrassCurve (SymmetricAlgebra R E)}
    (h₁ : V.map (map x p hp) = W.map (map x p hp)) (h₂ : V.map (map y q hq) = W.map (map y q hq)) :
    V = W :=
  WeierstrassCurve.ext
    (eq_of_map_eq hrs hx hy hp hps hq hqs (congrArg WeierstrassCurve.a₁ h₁)
      (congrArg WeierstrassCurve.a₁ h₂))
    (eq_of_map_eq hrs hx hy hp hps hq hqs (congrArg WeierstrassCurve.a₂ h₁)
      (congrArg WeierstrassCurve.a₂ h₂))
    (eq_of_map_eq hrs hx hy hp hps hq hqs (congrArg WeierstrassCurve.a₃ h₁)
      (congrArg WeierstrassCurve.a₃ h₂))
    (eq_of_map_eq hrs hx hy hp hps hq hqs (congrArg WeierstrassCurve.a₄ h₁)
      (congrArg WeierstrassCurve.a₄ h₂))
    (eq_of_map_eq hrs hx hy hp hps hq hqs (congrArg WeierstrassCurve.a₆ h₁)
      (congrArg WeierstrassCurve.a₆ h₂))

/-- Coordinate changes that agree over the two parts are equal. -/
theorem change_eq_of_map_eq {C D : WeierstrassCurve.VariableChange (SymmetricAlgebra R E)}
    (hC : C ∈ changes R E) (hD : D ∈ changes R E) (h₁ : C.map (map x p hp) = D.map (map x p hp))
    (h₂ : C.map (map y q hq) = D.map (map y q hq)) : C = D :=
  WeierstrassCurve.VariableChange.ext (hC.1.trans hD.1.symm)
    (eq_of_map_eq hrs hx hy hp hps hq hqs (congrArg WeierstrassCurve.VariableChange.r h₁)
      (congrArg WeierstrassCurve.VariableChange.r h₂))
    (eq_of_map_eq hrs hx hy hp hps hq hqs (congrArg WeierstrassCurve.VariableChange.s h₁)
      (congrArg WeierstrassCurve.VariableChange.s h₂))
    (eq_of_map_eq hrs hx hy hp hps hq hqs (congrArg WeierstrassCurve.VariableChange.t h₁)
      (congrArg WeierstrassCurve.VariableChange.t h₂))

variable (hab : a.comp x = b.comp y)
  (hz : letI := (a.comp x).toAlgebra; IsLocalization.Away (r * s) C)
  (hf : ∀ c v, f (c • v) = a c • f v) (hfs : Submodule.span C (Set.range f) = ⊤)
  (hg : ∀ c v, g (c • v) = b c • g v) (hfg : f.comp p = g.comp q)

include hab hz hf hfs hg hfg

/-- Functions over the two parts that agree over the intersection come from a unique function. -/
theorem existsUnique_ring {u : A} {v : B} (huv : a u = b v) : ∃! c : R, x c = u ∧ y c = v := by
  obtain ⟨w, hw, hwu, hwv⟩ := exists_glue_power (n := 0) hab hrs hx hy hz hp hps hq hf hfs hg hfg
    hqs (u := algebraMap A _ u) (Submodule.algebraMap_mem u) (v := algebraMap B _ v)
    (Submodule.algebraMap_mem v) (by rw [map_algebraMap, map_algebraMap, huv])
  obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hw
  refine ⟨c, ⟨by simpa using hwu, by simpa using hwv⟩, fun d hd => ?_⟩
  have := eq_of_map_eq hrs hx hy hp hps hq hqs (v := algebraMap R _ d) (w := algebraMap R _ c)
    (by rw [map_algebraMap, hd.1, hwu]) (by rw [map_algebraMap, hd.2, hwv])
  simpa using this

/-- Sections over the two parts that agree over the intersection come from a unique section. -/
theorem existsUnique_section {u : P} {v : Q} (huv : f u = g v) : ∃! e : E, p e = u ∧ q e = v := by
  have h1 {S M : Type u} [CommRing S] [AddCommGroup M] [Module S M] (m : M) :
      SymmetricAlgebra.ι S M m ∈ power S M 1 := by
    rw [power, pow_one]
    exact ⟨m, rfl⟩
  obtain ⟨w, hw, hwu, hwv⟩ := exists_glue_power (n := 1) hab hrs hx hy hz hp hps hq hf hfs hg hfg
    hqs (h1 u) (h1 v) (by rw [map_ι, map_ι, huv])
  rw [power, pow_one] at hw
  obtain ⟨c, rfl⟩ := hw
  rw [map_ι] at hwu hwv
  refine ⟨c, ⟨ι_injective _ _ hwu, ι_injective _ _ hwv⟩, fun d hd => ι_injective R E ?_⟩
  exact eq_of_map_eq hrs hx hy hp hps hq hqs (by rw [map_ι, map_ι, hd.1, hwu])
    (by rw [map_ι, map_ι, hd.2, hwv])

/-- Coordinate changes over the two parts that agree over the intersection come from a coordinate
change. -/
theorem exists_change {C : WeierstrassCurve.VariableChange (SymmetricAlgebra A P)}
    (hC : C ∈ changes A P) {D : WeierstrassCurve.VariableChange (SymmetricAlgebra B Q)}
    (hD : D ∈ changes B Q) (h : C.map (map a f hf) = D.map (map b g hg)) :
    ∃ K ∈ changes R E, K.map (map x p hp) = C ∧ K.map (map y q hq) = D := by
  have key {n : ℕ} {u : SymmetricAlgebra A P} (hu : u ∈ power A P n) {v : SymmetricAlgebra B Q}
      (hv : v ∈ power B Q n) (huv : map a f hf u = map b g hg v) :=
    exists_glue_power hab hrs hx hy hz hp hps hq hf hfs hg hfg hqs hu hv huv
  obtain ⟨s, hs, h₁, h₂⟩ := key hC.2.1 hD.2.1 (congrArg WeierstrassCurve.VariableChange.s h)
  obtain ⟨r, hr, h₃, h₄⟩ := key hC.2.2.1 hD.2.2.1 (congrArg WeierstrassCurve.VariableChange.r h)
  obtain ⟨t, ht, h₅, h₆⟩ := key hC.2.2.2 hD.2.2.2 (congrArg WeierstrassCurve.VariableChange.t h)
  exact ⟨⟨1, r, s, t⟩, ⟨rfl, hs, hr, ht⟩,
    WeierstrassCurve.VariableChange.ext ((map_one _).trans hC.1.symm) h₃ h₁ h₅,
    WeierstrassCurve.VariableChange.ext ((map_one _).trans hD.1.symm) h₄ h₂ h₆⟩

end ComplementaryLemmas.LineBundle

namespace ComplementaryLemmas.WeierstrassModuli

open WeierstrassCurve

section

variable {G X Y Z : Family.{u}} {a : Z ⟶ X} {b : Z ⟶ Y} {α : X ⟶ G} {β : Y ⟶ G}
  (h : a ≫ α = b ≫ β) {r s : G.R} (hrs : IsCoprime r s)
  (hx : letI := α.ring.hom.toAlgebra; IsLocalization.Away r X.R)
  (hy : letI := β.ring.hom.toAlgebra; IsLocalization.Away s Y.R)
  (hz : letI := (α.ring ≫ a.ring).hom.toAlgebra; IsLocalization.Away (r * s) Z.R)

include h hrs hx hy hz

/-- Maps from the two parts that agree on the intersection come from a unique map. -/
theorem existsUnique_desc {H : Family.{u}} {φ : X ⟶ H} {ψ : Y ⟶ H} (hφψ : a ≫ φ = b ≫ ψ) :
    ∃! χ : G ⟶ H, α ≫ χ = φ ∧ β ≫ χ = ψ := by
  have := G.invertible
  have := X.invertible
  have := Y.invertible
  have := Z.invertible
  have hab : a.ring.hom.comp α.ring.hom = b.ring.hom.comp β.ring.hom :=
    congrArg (fun f : Z ⟶ G => f.ring.hom) h
  have hfg : a.line.comp α.line = b.line.comp β.line := congrArg Family.Hom.line h
  have hring (c : H.R) := LineBundle.existsUnique_ring hrs hx hy α.line_smul α.span_line β.line_smul
    β.span_line hab hz a.line_smul a.span_line b.line_smul hfg (u := φ.ring.hom c)
    (v := ψ.ring.hom c) (congrArg (fun f : Z ⟶ H => f.ring.hom c) hφψ)
  have hline (v : H.L) := LineBundle.existsUnique_section hrs hx hy α.line_smul α.span_line
    β.line_smul β.span_line hab hz a.line_smul a.span_line b.line_smul hfg (u := φ.line v)
    (v := ψ.line v) (congrArg (fun f : Z ⟶ H => f.line v) hφψ)
  choose k hk hk' using hring
  choose l hl hl' using hline
  let K : H.R →+* G.R := {
    toFun := k
    map_one' := (hk' 1 1 (by simp)).symm
    map_mul' c d := (hk' (c * d) (k c * k d) (by simp [hk])).symm
    map_zero' := (hk' 0 0 (by simp)).symm
    map_add' c d := (hk' (c + d) (k c + k d) (by simp [hk])).symm }
  let L : H.L →+ G.L := {
    toFun := l
    map_zero' := (hl' 0 0 (by simp)).symm
    map_add' v w := (hl' (v + w) (l v + l w) (by simp [hl])).symm }
  have hKL (c : H.R) (v : H.L) : L (c • v) = K c • L v :=
    (hl' (c • v) (k c • l v) ⟨by rw [α.line_smul, (hk c).1, (hl v).1, φ.line_smul],
      by rw [β.line_smul, (hk c).2, (hl v).2, ψ.line_smul]⟩).symm
  have hspan : Submodule.span G.R (Set.range L) = ⊤ := by
    refine LineBundle.mem_of_span_eq_top hrs hx hy α.line_smul β.line_smul _
      (top_unique (φ.span_line.ge.trans (Submodule.span_mono ?_)))
      (top_unique (ψ.span_line.ge.trans (Submodule.span_mono ?_)))
    · rintro _ ⟨v, rfl⟩
      exact ⟨L v, Submodule.subset_span ⟨v, rfl⟩, (hl v).1⟩
    · rintro _ ⟨v, rfl⟩
      exact ⟨L v, Submodule.subset_span ⟨v, rfl⟩, (hl v).2⟩
  have hchange {Γ : Type u} [Group Γ] {a b α β φ ψ : Γ} (h : a * α = b * β) (h' : a * φ = b * ψ) :
      α⁻¹ * φ = β⁻¹ * ψ := by
    simpa [mul_assoc] using congrArg₂ (fun u v => u⁻¹ * v) h h'
  obtain ⟨D, hD, hD₁, hD₂⟩ := LineBundle.exists_change hrs hx hy α.line_smul α.span_line β.line_smul
    β.span_line hab hz a.line_smul a.span_line b.line_smul hfg
    (mul_mem (inv_mem α.change_mem) φ.change_mem) (mul_mem (inv_mem β.change_mem) ψ.change_mem) <|
      (map_mul (VariableChange.mapHom (LineBundle.map _ _ a.line_smul)) _ _).trans <| .trans
        (by
          rw [map_inv, map_inv]
          exact hchange (congrArg Family.Hom.change h) (congrArg Family.Hom.change hφψ))
        (map_mul (VariableChange.mapHom (LineBundle.map _ _ b.line_smul)) _ _).symm
  have hW {V : Family.{u}} {γ : V ⟶ G} {ξ : V ⟶ H} (hγK : γ.ring.hom.comp K = ξ.ring.hom)
      (hγL : γ.line.comp L = ξ.line)
      (hγD : D.map (LineBundle.map _ _ γ.line_smul) = γ.change⁻¹ * ξ.change) :
      (D • H.W.map (LineBundle.map K L hKL)).map (LineBundle.map _ _ γ.line_smul) =
        G.W.map (LineBundle.map _ _ γ.line_smul) := by
    have e : (LineBundle.map _ _ γ.line_smul).comp (LineBundle.map K L hKL) =
        LineBundle.map _ _ ξ.line_smul :=
      LineBundle.hom_ext (fun c => by simpa using DFunLike.congr_fun hγK c)
        fun v => by simpa using congrArg (SymmetricAlgebra.ι _ _) (DFunLike.congr_fun hγL v)
    rw [← map_variableChange, WeierstrassCurve.map_map, e, hγD, mul_smul, ξ.smul_map,
      inv_smul_eq_iff, γ.smul_map]
  let χ : G ⟶ H := {
    ring := CommRingCat.ofHom K
    line := L
    line_smul := hKL
    span_line := hspan
    change := D
    change_mem := hD
    smul_map := LineBundle.curve_eq_of_map_eq hrs hx hy α.line_smul α.span_line β.line_smul
      β.span_line
      (hW (RingHom.ext fun c => (hk c).1) (AddMonoidHom.ext fun v => (hl v).1) hD₁)
      (hW (RingHom.ext fun c => (hk c).2) (AddMonoidHom.ext fun v => (hl v).2) hD₂) }
  have ext {V : Family.{u}} {γ : V ⟶ G} {ξ : V ⟶ H} (h₁ : ∀ c, γ.ring.hom (k c) = ξ.ring.hom c)
      (h₂ : ∀ v, γ.line (l v) = ξ.line v)
      (h₃ : D.map (LineBundle.map _ _ γ.line_smul) = γ.change⁻¹ * ξ.change) : γ ≫ χ = ξ :=
    Family.Hom.ext (CommRingCat.hom_ext (RingHom.ext h₁)) (AddMonoidHom.ext h₂)
      ((congrArg (γ.change * ·) h₃).trans (mul_inv_cancel_left _ _))
  refine ⟨χ, ⟨ext (fun c => (hk c).1) (fun v => (hl v).1) hD₁,
    ext (fun c => (hk c).2) (fun v => (hl v).2) hD₂⟩, ?_⟩
  rintro χ' ⟨rfl, rfl⟩
  refine Family.Hom.ext (CommRingCat.hom_ext (RingHom.ext fun c => hk' c _ ⟨rfl, rfl⟩))
    (AddMonoidHom.ext fun v => hl' v _ ⟨rfl, rfl⟩) (LineBundle.change_eq_of_map_eq hrs hx hy
      α.line_smul α.span_line β.line_smul β.span_line χ'.change_mem hD ?_ ?_)
  · exact (inv_mul_cancel_left _ _).symm.trans hD₁.symm
  · exact (inv_mul_cancel_left _ _).symm.trans hD₂.symm

/-- A family over `Spec R` is the pushout of its restrictions to the two parts of an open cover. -/
theorem isPushout : IsPushout a b α β :=
  have key {H : Family.{u}} {φ : X ⟶ H} {ψ : Y ⟶ H} (w : a ≫ φ = b ≫ ψ) :=
    existsUnique_desc h hrs hx hy hz w
  ⟨⟨h⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s => (key s.condition).choose)
    (fun s => (key s.condition).choose_spec.1.1) (fun s => (key s.condition).choose_spec.1.2)
    fun s _ h₁ h₂ => (key s.condition).choose_spec.2 _ ⟨h₁, h₂⟩⟩⟩

end

end ComplementaryLemmas.WeierstrassModuli
