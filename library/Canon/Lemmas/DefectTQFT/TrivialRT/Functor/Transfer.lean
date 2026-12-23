/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.Absorb
import Canon.Lemmas.DefectTQFT.Bord.AttachCylinder
import Canon.Lemmas.DefectTQFT.Bord.UnionValid
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Existence
import Canon.Lemmas.DefectTQFT.TrivialRT.Functor.Kernel

/-!
# The state sums form transfer maps

If the state sums of decorations do not see an isomorphism relative to the ends, is composed
by gluing along an end, multiplies under disjoint union and follows renumberings, then it descends
to the morphisms of decorated bordisms and composes there: the cylinder gives an idempotent,
since two cylinders on each other are a cylinder, and it is absorbed on both sides.

## Main results

* `DefectTQFT.exists_isStateSumTransfer_of`: transfer maps from these properties.
-/

open CategoryTheory Finset

universe u

noncomputable section

namespace DefectTQFT

open StratifiedComplex Prebordism

variable {k : Type u} [Field k]

/-- The cylinder on the empty object has no simplices. -/
theorem prism_empty_label {n : ℕ} (D : DefectData.{u} n) (s : Finset ℕ) :
    (prism (DefectObj.empty D).complex).label s = none := by
  change prismLabel (DefectObj.empty D).complex s = none
  unfold prismLabel
  split_ifs <;> rfl

/-- The state sum of a complex without simplices is one. -/
theorem stateSum_of_label_eq_none {K : StratifiedComplex (trivialRTLabel k) 0}
    (hK : ∀ s, K.label s = none) {M N : StratifiedComplex (trivialRTLabel k) 1}
    (hM : ∀ s, M.label s = none) (hN : ∀ s, N.label s = none) (c : GraphChoices K) (fi fo : ℕ → ℕ)
    (cin : ObjectColouring M) (cout : ObjectColouring N) : c.stateSum fi fo cin cout = 1 := by
  have h₁ : IsEmpty (SurfaceCell K) := ⟨fun t => by simpa [hK] using t.label_eq⟩
  have h₂ : IsEmpty (LineCell K) := ⟨fun t => by simpa [hK] using t.label_eq⟩
  have h₃ : IsEmpty (SurfaceCell M) := ⟨fun t => by simpa [hM] using t.label_eq⟩
  have h₄ : IsEmpty (SurfaceCell N) := ⟨fun t => by simpa [hN] using t.label_eq⟩
  have h₅ : IsEmpty (LineCell M) := ⟨fun t => by simpa [hM] using t.label_eq⟩
  have h₆ : IsEmpty (LineCell N) := ⟨fun t => by simpa [hN] using t.label_eq⟩
  have h₇ : IsEmpty (GraphChoices.LineVertex K M N fi fo) :=
    ⟨fun z => by simpa [hK] using z.2.1⟩
  have h₈ : IsEmpty (PointVertex K) := ⟨fun z => by simpa [hK] using z.2⟩
  have h₉ : IsEmpty {p : Finset ℕ × kˣ // K.label p.1 = some (regionLabel p.2)} :=
    ⟨fun z => by simpa [hK] using z.2⟩
  have h₁₀ : IsEmpty (Flag K) := ⟨fun f => h₁.false f.1⟩
  have h₁₁ : IsEmpty (Incidence K) := ⟨fun i => h₂.false i.1⟩
  simp [GraphChoices.stateSum, GraphChoices.regionWeight, GraphChoices.surfaceEndWeight,
    GraphChoices.lineEndWeight, finprod_of_isEmpty]
  rw [finsum_unique, finsum_unique]

/-- A surface has finitely many colourings. -/
theorem finite_objectColouring (M : StratifiedComplex (trivialRTLabel k) 1) :
    Finite (ObjectColouring M) :=
  inferInstance

variable
  (hinv : ∀ {M N : DefectObj (trivialRTData k)} {W W' : Prebordism M N}, W.IsDecorated →
    W'.IsDecorated → W.IsoRelEnds W' → ∀ {μ : ObjectMarking M.complex}
      {ν : ObjectMarking N.complex} (d : Decoration W.complex W.inMap W.outMap μ ν)
      (d' : Decoration W'.complex W'.inMap W'.outMap μ ν), d.stateSumMap = d'.stateSumMap)
  (hunion : ∀ {M N P : DefectObj (trivialRTData k)} {W : Prebordism M N} {V : Prebordism N P}
    {U : Prebordism M P}, W.IsDecorated → V.IsDecorated → ∀ {r r' : ℕ → ℕ},
    Set.InjOn r W.complex.vertices → Set.InjOn r' V.complex.vertices →
    (∀ v ∈ N.complex.vertices, r (W.outMap v) = r' (V.inMap v)) →
    (∀ s ∈ (W.complex.map r).faces, s ∈ (V.complex.map r').faces →
      ∃ t ∈ N.complex.faces, t.image (r ∘ W.outMap) = s) →
    U.complex = (W.complex.map r).union (V.complex.map r') →
    (∀ v ∈ M.complex.vertices, U.inMap v = r (W.inMap v)) →
    (∀ v ∈ P.complex.vertices, U.outMap v = r' (V.outMap v)) →
    ∀ {μ : ObjectMarking M.complex} {ν : ObjectMarking N.complex} {π : ObjectMarking P.complex}
      (d : Decoration W.complex W.inMap W.outMap μ ν)
      (d' : Decoration V.complex V.inMap V.outMap ν π)
      (dU : Decoration U.complex U.inMap U.outMap μ π),
      dU.stateSumMap = d'.stateSumMap ∘ₗ d.stateSumMap)
  (htensor : ∀ {M N M' N' : DefectObj (trivialRTData k)} {W : Prebordism M N}
    {V : Prebordism M' N'}, W.IsDecorated → V.IsDecorated →
    ∀ {μ : ObjectMarking M.complex} {ν : ObjectMarking N.complex}
      {μ' : ObjectMarking M'.complex} {ν' : ObjectMarking N'.complex}
      {ρ : ObjectMarking (M.tensor M').complex} {σ : ObjectMarking (N.tensor N').complex}
      (d : Decoration W.complex W.inMap W.outMap μ ν)
      (d' : Decoration V.complex V.inMap V.outMap μ' ν')
      (dT : Decoration (W.tensor V).complex (W.tensor V).inMap (W.tensor V).outMap ρ σ)
      {a : ObjectColouring M.complex} {b : ObjectColouring M'.complex}
      {c : ObjectColouring (M.tensor M').complex} {a' : ObjectColouring N.complex}
      {b' : ObjectColouring N'.complex} {c' : ObjectColouring (N.tensor N').complex},
      RestrictsToParts M M' μ μ' ρ a b c → RestrictsToParts N N' ν ν' σ a' b' c' →
      dT.1.stateSum (W.tensor V).inMap (W.tensor V).outMap c c' =
        d.1.stateSum W.inMap W.outMap a a' * d'.1.stateSum V.inMap V.outMap b b')
  (hrenumber : ∀ {M N : DefectObj (trivialRTData k)} {f : ℕ → ℕ},
    Set.InjOn f M.complex.vertices → N.complex = M.complex.map f →
    ∀ {μ : ObjectMarking M.complex} {ν : ObjectMarking N.complex} {a : ObjectColouring M.complex}
      {b : ObjectColouring M.complex} {b' : ObjectColouring N.complex}, AgreeAlong f μ b ν b' →
      ∀ (d : Decoration (Prebordism.cylinder M).complex (Prebordism.cylinder M).inMap
          (Prebordism.cylinder M).outMap μ μ)
        (d' : Decoration (Prebordism.renumber M N f).complex (Prebordism.renumber M N f).inMap
          (Prebordism.renumber M N f).outMap μ ν),
        d'.1.stateSum (Prebordism.renumber M N f).inMap (Prebordism.renumber M N f).outMap a b' =
          d.1.stateSum (Prebordism.cylinder M).inMap (Prebordism.cylinder M).outMap a b)

include hinv hunion htensor hrenumber in
/-- The state sums form transfer maps, given invariance under isomorphisms
relative to the ends, gluing, disjoint unions and renumberings. -/
theorem exists_isStateSumTransfer_of : ∃ K : TransferMaps k, IsStateSumTransfer K := by
  classical
  let dec : ∀ {X Y : DefectObj (trivialRTData k)} {W : Prebordism X Y}, W.IsDecorated →
      ∀ μ ν, Decoration W.complex W.inMap W.outMap μ ν :=
    fun hW μ ν => (nonempty_decoration hW μ ν).some
  -- the map of a bordism
  let S : ∀ {X Y : DefectObj (trivialRTData k)}, DefectBordism X Y →
      ∀ μ ν, (ObjectColouring X.complex → k) →ₗ[k] (ObjectColouring Y.complex → k) :=
    fun W μ ν => (dec W.isDecorated μ ν).stateSumMap
  let K : TransferMaps k := fun X Y φ μ ν => Quotient.liftOn φ (fun W => S W μ ν)
    fun W W' h => hinv W.isDecorated W'.isDecorated
      (DefectBordism.equivalent_iff_isoRelEnds.1 h) _ _
  have hK : ∀ {X Y : DefectObj (trivialRTData k)} (W : DefectBordism X Y) μ ν,
      K X Y W.toHom μ ν = S W μ ν := fun W μ ν => rfl
  -- a composite has the middle cylinder between the two parts
  have hcomp : ∀ {X Y P : DefectObj (trivialRTData k)} (W : DefectBordism X Y)
      (V : DefectBordism Y P) μ ν π,
      S (W.comp V) μ π = S V ν π ∘ₗ (S (DefectBordism.cylinder Y) ν ν ∘ₗ S W μ ν) := by
    intro X Y P W V μ ν π
    have hW := W.hasEnds
    have hV := V.hasEnds
    let U : Prebordism X Y := .mk ((W.complex.map (3 * ·)).union
      ((prism Y.complex).map (collarMap W.toPrebordism V.toPrebordism)))
      (fun v => 3 * W.inMap v) (fun v => 3 * V.inMap v + 2)
    have hcap₁ : ∀ s ∈ (W.complex.map (3 * ·)).faces,
        s ∈ ((prism Y.complex).map (collarMap W.toPrebordism V.toPrebordism)).faces →
        ∃ t ∈ Y.complex.faces, t.image ((3 * ·) ∘ W.outMap) = s := fun s hs hs' => by
      obtain ⟨t, ht, hts, -⟩ := (meet_left hW hV).exists_image s hs hs'
      exact ⟨t, ht, hts⟩
    have hmid₁ : ∀ v ∈ Y.complex.vertices,
        3 * W.outMap v = collarMap W.toPrebordism V.toPrebordism (3 * v) := fun v _ => by
      rw [collarMap_low _ _ (by omega : 3 * v % 3 = 0), Nat.mul_div_cancel_left v (by omega)]
      rfl
    have hout₁ : ∀ v ∈ Y.complex.vertices,
        3 * V.inMap v + 2 = collarMap W.toPrebordism V.toPrebordism (3 * v + 2) := fun v _ => by
      rw [collarMap_high _ _ (by omega : (3 * v + 2) % 3 = 2),
        show (3 * v + 2) / 3 = v by omega]
      rfl
    have hU : U.IsDecorated := isDecorated_of_union (W := W.toPrebordism)
      (V := Prebordism.cylinder Y) (U := U) W.isDecorated (isDecorated_cylinder Y) (injOn_three _)
      (injOn_collarMap hW hV) hmid₁ hcap₁ rfl (fun _ _ => rfl) hout₁
    have h₁ : (dec hU μ ν).stateSumMap = S (DefectBordism.cylinder Y) ν ν ∘ₗ S W μ ν :=
      hunion (W := W.toPrebordism) (V := Prebordism.cylinder Y) (U := U) W.isDecorated
        (isDecorated_cylinder Y) (injOn_three _) (injOn_collarMap hW hV) hmid₁ hcap₁ rfl
        (fun _ _ => rfl) hout₁ _ _ _
    rw [← h₁]
    exact hunion (W := U) (V := V.toPrebordism) (U := W.toPrebordism.comp V.toPrebordism)
      hU V.isDecorated (r := id) (r' := (3 * · + 2)) (Set.injOn_id _) (injOn_three_add_two _)
      (fun v _ => rfl)
      (fun s hs hs' => by
        rw [StratifiedComplex.map_id] at hs
        obtain ⟨t, ht, hts, -⟩ := (meet_right hW hV).exists_image s hs hs'
        exact ⟨t, ht, hts⟩)
      (by rw [StratifiedComplex.map_id]; rfl) (fun _ _ => rfl) (fun _ _ => rfl) _ _ _
  -- two cylinders on each other are one
  have hidem : ∀ (Y : DefectObj (trivialRTData k)) ν, S (DefectBordism.cylinder Y) ν ν ∘ₗ
      S (DefectBordism.cylinder Y) ν ν = S (DefectBordism.cylinder Y) ν ν := by
    intro Y ν
    obtain ⟨e, hei, heo⟩ := exists_iso_prism_stack Y
    let U : Prebordism Y Y := .mk (((prism Y.complex).map stackMap).union
      ((prism Y.complex).map (3 * · + 2))) (fun v => 3 * v) (fun v => 3 * (3 * v + 2) + 2)
    have hmid : ∀ v ∈ Y.complex.vertices, stackMap (3 * v + 2) = 3 * (3 * v) + 2 := fun v _ => by
      simp [stackMap, show (3 * v + 2) % 3 = 2 by omega, show (3 * v + 2) / 3 = v by omega]
    have hin : ∀ v ∈ Y.complex.vertices, 3 * v = stackMap (3 * v) := fun v _ => by
      simp [stackMap]
    have hcap : ∀ s ∈ ((prism Y.complex).map stackMap).faces,
        s ∈ ((prism Y.complex).map (3 * · + 2)).faces →
        ∃ t ∈ Y.complex.faces, t.image (stackMap ∘ (3 * · + 2)) = s := fun s hs hs' => by
      obtain ⟨q, hq, rfl⟩ := exists_of_mem_faces_map hs
      have hlev : ∀ p ∈ q, p % 3 = 2 := fun p hp => by
        have h := mod_of_mem_map_three_add_two (mem_vertices_of_mem hs' (mem_image_of_mem _ hp))
        simp only [stackMap] at h
        split_ifs at h with h' <;> omega
      obtain ⟨ht, htq, -⟩ := exists_of_level hq hlev
      exact ⟨_, ht, by rw [← image_image, htq]⟩
    have hcyl := isDecorated_cylinder Y
    have hU : U.IsDecorated := isDecorated_of_union (W := Prebordism.cylinder Y)
      (V := Prebordism.cylinder Y) (U := U) hcyl hcyl injective_stackMap.injOn
      (injOn_three_add_two _) hmid hcap rfl hin (fun _ _ => rfl)
    exact (hunion (W := Prebordism.cylinder Y) (V := Prebordism.cylinder Y) (U := U) hcyl hcyl
      injective_stackMap.injOn (injOn_three_add_two _) hmid hcap rfl hin (fun _ _ => rfl)
      (dec hcyl ν ν) (dec hcyl ν ν) (dec hU ν ν)).symm.trans
      (hinv hU hcyl ⟨e, hei, heo⟩ _ _)
  have habs : ∀ {X Y : DefectObj (trivialRTData k)} (W : DefectBordism X Y) μ ν,
      S (DefectBordism.cylinder Y) ν ν ∘ₗ S W μ ν = S W μ ν := fun {X Y} W μ ν => by
    have h : S (W.comp (DefectBordism.cylinder Y)) μ ν = S W μ ν := by
      rw [← hK, ← hK, ← DefectBordism.toHom_comp, DefectBordism.toHom_cylinder, Category.comp_id]
    rw [hcomp W (DefectBordism.cylinder Y) μ ν ν, ← LinearMap.comp_assoc, hidem] at h
    exact h
  refine ⟨K, fun X Y μ ν W d => ?_, fun X Y P φ ψ μ ν π => ?_, fun m m' g => ?_,
    fun X Y X' Y' φ ψ μ μ' ν ν' ρ σ e e' he he' g h a b => ?_,
    fun X Y f hf hY μ ν b b' hb g => ?_⟩
  · exact hinv W.isDecorated W.isDecorated (IsoRelEnds.refl W.hasEnds) _ d
  · obtain ⟨W, rfl⟩ := DefectBordism.exists_toHom_eq φ
    obtain ⟨V, rfl⟩ := DefectBordism.exists_toHom_eq ψ
    rw [DefectBordism.toHom_comp, hK, hK, hK, hcomp W V μ ν π, habs]
  · rw [← DefectBordism.toHom_cylinder, hK]
    funext y
    have : ∀ x : ObjectColouring (DefectObj.empty (trivialRTData k)).complex, x = y := fun x =>
      Prod.ext (funext fun s => absurd s.label_eq (Option.some_ne_none _).symm)
        (funext fun s => absurd s.label_eq (Option.some_ne_none _).symm)
    refine (finsum_eq_single _ y fun x hx => absurd (this x) hx).trans ?_
    exact (congrArg (· * g y) (stateSum_of_label_eq_none
      (M := (DefectObj.empty (trivialRTData k)).complex)
      (N := (DefectObj.empty (trivialRTData k)).complex) (prism_empty_label (trivialRTData k))
      (fun _ => rfl) (fun _ => rfl) _ _ _ _ _)).trans (one_mul _)
  · obtain ⟨W, rfl⟩ := DefectBordism.exists_toHom_eq φ
    obtain ⟨V, rfl⟩ := DefectBordism.exists_toHom_eq ψ
    rw [show DefectObj.tensorMor W.toHom V.toHom = (W.tensor V).toHom from rfl, hK, hK, hK]
    change ∑ᶠ c, _ * _ = (∑ᶠ x, _ * _) * ∑ᶠ y, _ * _
    have := finite_objectColouring (k := k) X.complex
    have := finite_objectColouring (k := k) X'.complex
    have := finite_objectColouring (k := k) (X.tensor X').complex
    have := Fintype.ofFinite (ObjectColouring X.complex)
    have := Fintype.ofFinite (ObjectColouring X'.complex)
    have := Fintype.ofFinite (ObjectColouring (X.tensor X').complex)
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      Fintype.sum_mul_sum, ← e.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [Equiv.symm_apply_apply]
    have hxy := htensor W.isDecorated V.isDecorated (dec W.isDecorated μ ν)
      (dec V.isDecorated μ' ν') (dec (W.tensor V).isDecorated ρ σ) ((he x y _).2 rfl)
      ((he' a b _).2 rfl)
    exact (congrArg (· * (g x * h y)) hxy).trans (mul_mul_mul_comm _ _ _ _)
  · rw [show DefectObj.renameHom f hf hY = (DefectBordism.renumber f hf hY).toHom from rfl, hK,
      ← DefectBordism.toHom_cylinder, hK]
    exact finsum_congr fun a => congrArg (· * g a)
      (hrenumber hf hY hb (dec (DefectBordism.cylinder X).isDecorated μ μ)
        (dec (DefectBordism.renumber f hf hY).isDecorated μ ν))

end DefectTQFT
