/-
Disjoint union and gluing.
-/
import Canon.Lemmas.DefectTQFT.Bord.CategoryLaws

/-!
# Disjoint union is functorial

* `DefectTQFT.Prebordism.prism_map`, `prism_union`: cylinders on renumbered and disjoint objects.
* `isoRelEnds_tensor_comp`, `isoRelEnds_tensor_cylinder`: interchange and units.
* `CollarEquiv.tensor`: disjoint union respects the relation.
* `renumber_tensor_renumber_collarEquiv`: disjoint unions of renumbering cylinders.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n} {M M' N N' P P' : DefectObj D}

namespace Prebordism

/-- The renumbering of a cylinder over one of an object. -/
def levelMap (f : ℕ → ℕ) (p : ℕ) : ℕ := 3 * f (p / 3) + p % 3

/-- The renumbering that puts the two parts of a cylinder or composite side by side. -/
def tensorMap (x : ℕ) : ℕ := 2 * (3 * (x / 3 / 2) + x % 3) + x / 3 % 2

theorem injective_tensorMap : Function.Injective tensorMap := fun x y h => by
  simp only [tensorMap] at h; omega

theorem injective_levelMap {f : ℕ → ℕ} (hf : StrictMono f) : Function.Injective (levelMap f) :=
  fun x y h => by
    simp only [levelMap] at h
    have h1 : f (x / 3) = f (y / 3) := by omega
    have := hf.injective h1
    omega

/-- The simplices of a cylinder. -/
theorem label_prism_def (K : StratifiedComplex D.Label 1) (s : Finset ℕ) :
    (prism K).label s = prismLabel K s :=
  rfl

/-- The sign of a top simplex of a cylinder. -/
theorem orient_prism {K : StratifiedComplex D.Label 1} {s : Finset ℕ} (h : (prism K).IsTop s) :
    (prism K).orient s = K.orient (s.image (· / 3)) *
      (-1) ^ ((s.filter fun p => ∃ q ∈ s, q % 3 < p % 3).card + 1) :=
  if_pos h

/-- The simplex below a top simplex of a cylinder is top. -/
theorem isTop_image_of_isTop_prism {K : StratifiedComplex D.Label 1} {s : Finset ℕ}
    (h : (prism K).IsTop s) : K.IsTop (s.image (· / 3)) := by
  obtain ⟨x, hx, hc⟩ := h
  obtain ⟨hst, hl⟩ := label_prism hx
  have := card_le_card_image_div_add_one s hst.1 hst.2
  have := K.card_le hl
  exact ⟨x, hl, by omega⟩

/-- The cylinder on an image under an increasing renumbering. -/
theorem prism_map {f : ℕ → ℕ} (hf : StrictMono f) (K : StratifiedComplex D.Label 1) :
    prism (K.map f) = (prism K).map (levelMap f) := by
  have hi := hf.injective
  have hl := injective_levelMap hf
  have hdiv : ∀ p, levelMap f p / 3 = f (p / 3) := fun p => by simp only [levelMap]; omega
  have hmod : ∀ p, levelMap f p % 3 = p % 3 := fun p => by simp only [levelMap]; omega
  have himg : ∀ s : Finset ℕ, (s.image (levelMap f)).image (· / 3) = (s.image (· / 3)).image f :=
    fun s => by rw [image_image, image_image]; exact image_congr fun p _ => hdiv p
  have hcond : ∀ s : Finset ℕ,
      ((∀ p ∈ s.image (levelMap f), ∀ q ∈ s.image (levelMap f), p % 3 ≤ q % 3 + 1) ∧
        (∀ p ∈ s.image (levelMap f), ∀ q ∈ s.image (levelMap f),
          p % 3 < q % 3 → p / 3 ≤ q / 3)) ↔
      ((∀ p ∈ s, ∀ q ∈ s, p % 3 ≤ q % 3 + 1) ∧
        ∀ p ∈ s, ∀ q ∈ s, p % 3 < q % 3 → p / 3 ≤ q / 3) := fun s => by
    simp only [forall_mem_image, hdiv, hmod, hf.le_iff_le]
  have hlab : ∀ s ∈ (prism K).faces,
      (prism (K.map f)).label (s.image (levelMap f)) = (prism K).label s := by
    intro s hs
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨hst, hk⟩ := label_prism hx
    rw [hx, label_prism_def, prismLabel, if_pos ((hcond s).2 hst), himg,
      label_map_image hi.injOn (subset_vertexFinset (mem_faces.2 (by rw [hk]; rfl))), hk]
  refine eq_map hl.injOn hlab (fun t ht => ?_) fun s hs => ?_
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ht
    obtain ⟨hst, hk⟩ := label_prism hx
    obtain ⟨r, hr, he⟩ := exists_of_mem_faces_map (mem_faces.2 (by rw [hk]; rfl))
    let inv : ℕ → ℕ := fun p => 3 * Function.invFun f (p / 3) + p % 3
    have hinv : ∀ p ∈ t, levelMap f (inv p) = p := fun p hp => by
      obtain ⟨w, -, hw⟩ := mem_image.1 (he.symm ▸ mem_image_of_mem (· / 3) hp)
      simp only [inv, levelMap]
      rw [show (3 * Function.invFun f (p / 3) + p % 3) / 3 = Function.invFun f (p / 3) by omega,
        show (3 * Function.invFun f (p / 3) + p % 3) % 3 = p % 3 by omega,
        show f (Function.invFun f (p / 3)) = p / 3 from Function.invFun_eq ⟨w, hw⟩]
      omega
    have hts : (t.image inv).image (levelMap f) = t := by
      rw [image_image]
      exact (image_congr hinv).trans image_id
    refine ⟨t.image inv, ?_, hts⟩
    have h2 := (hcond (t.image inv)).1 (by rwa [hts])
    rw [mem_faces, label_prism_def, prismLabel, if_pos h2]
    have h3 : ((t.image inv).image (· / 3)).image f = t.image (· / 3) := by rw [← himg, hts]
    rw [← label_map_image hi.injOn (f := f) (P := K) ?_, h3, hk]
    · rfl
    · have : (t.image inv).image (· / 3) = r := image_injective hi (h3.trans he.symm)
      exact this ▸ subset_vertexFinset hr
  · have hK := isTop_image_of_isTop_prism hs
    obtain ⟨x, hx, hc⟩ := hs
    have hT : (prism (K.map f)).IsTop (s.image (levelMap f)) :=
      ⟨x, (hlab s (mem_faces.2 (by rw [hx]; rfl))).trans hx, by rwa [card_image_of_injective _ hl]⟩
    rw [orient_prism hT, orient_prism ⟨x, hx, hc⟩, himg, (orient_map_image hi.injOn hK).2]
    have h1 : relabelSign f (s.image (· / 3)) = 1 := by
      rw [relabelSign, filter_false_of_mem fun p _ h => (hf h.1).asymm h.2, card_empty, pow_zero]
    have h2 : relabelSign (levelMap f) s = 1 := by
      rw [relabelSign, filter_false_of_mem fun p _ h => ?_, card_empty, pow_zero]
      have h' : levelMap f p.2 < levelMap f p.1 := h.2
      simp only [levelMap] at h'
      rcases (show p.1 / 3 ≤ p.2 / 3 by omega).lt_or_eq with h3 | h3
      · have := hf h3; omega
      · rw [h3] at h'; omega
    have h3 : ((s.image (levelMap f)).filter fun p => ∃ q ∈ s.image (levelMap f), q % 3 < p % 3) =
        (s.filter fun p => ∃ q ∈ s, q % 3 < p % 3).image (levelMap f) := by
      ext p
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hlt⟩
        exact ⟨x, ⟨hx, y, hy, by rwa [hmod, hmod] at hlt⟩, rfl⟩
      · rintro ⟨x, ⟨hx, y, hy, hlt⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by rwa [hmod, hmod]⟩
    rw [h1, h2, h3, card_image_of_injective _ hl]
    simp

/-- The cylinder on a disjoint union. -/
theorem prism_union {K K' : StratifiedComplex D.Label 1}
    (hd : Disjoint K.vertices K'.vertices) : prism (K.union K') = (prism K).union (prism K') := by
  have hd' : Disjoint (prism K).vertices (prism K').vertices := Set.disjoint_left.2 fun p h h' =>
    Set.disjoint_left.1 hd (mem_vertices_prism.1 h) (mem_vertices_prism.1 h')
  have hl : ∀ s, (prism (K.union K')).label s = ((prism K).union (prism K')).label s := fun s => by
    show prismLabel _ s = (prismLabel K s).or (prismLabel K' s)
    unfold prismLabel
    split_ifs <;> rfl
  refine ext_of_isTop hl fun s hs => ?_
  have hb := isTop_image_of_isTop_prism hs
  rw [orient_prism hs]
  show _ = if ((prism K).label s).isSome then _ else _
  rcases (faces_union K K').subset hb.mem_faces with h | h
  · have hKT := ((Sub.union_left K K').isTop_iff h).1 hb
    obtain ⟨x, hx, hc⟩ := hs
    have hx' : (prism K).label s = some x := by
      have hst := (label_prism hx).1
      rw [label_prism_def, prismLabel, if_pos hst, ← (Sub.union_left K K').label_eq _ h]
      exact (label_prism hx).2
    rw [if_pos (by rw [hx']; rfl), orient_prism ⟨x, hx', hc⟩,
      (Sub.union_left K K').orient_eq _ hKT]
  · have hsub := Sub.union_right_of_disjoint hd
    have hKT := (hsub.isTop_iff h).1 hb
    obtain ⟨x, hx, hc⟩ := hs
    have hst := (label_prism hx).1
    have hx' : (prism K').label s = some x := by
      rw [label_prism_def, prismLabel, if_pos hst, ← hsub.label_eq _ h]
      exact (label_prism hx).2
    have hno : ¬ ((prism K).label s).isSome := fun hK =>
      not_mem_faces_of_disjoint hd' hK (mem_faces.2 (by rw [hx']; rfl))
    rw [if_neg hno, orient_prism ⟨x, hx', hc⟩, hsub.orient_eq _ hKT]

/-- The cylinder on a disjoint union of objects. -/
theorem prism_tensor (M N : DefectObj D) : prism (M.tensor N).complex =
    ((prism M.complex).map (levelMap (2 * ·))).union
      ((prism N.complex).map (levelMap (2 * · + 1))) := by
  show prism ((M.complex.map (2 * ·)).union (N.complex.map (2 * · + 1))) = _
  rw [prism_union (disjoint_map_two _ _),
    prism_map (fun a b h => by omega),
    prism_map (fun a b h => by omega)]

theorem tensorMap_level_even (p : ℕ) : tensorMap (levelMap (2 * ·) p) = 2 * p := by
  simp only [tensorMap, levelMap]; omega

theorem tensorMap_level_odd (p : ℕ) : tensorMap (levelMap (2 * · + 1) p) = 2 * p + 1 := by
  simp only [tensorMap, levelMap]; omega

/-- The cylinder on a disjoint union is the disjoint union of the cylinders. -/
theorem isoRelEnds_tensor_cylinder (M N : DefectObj D) :
    (cylinder (M.tensor N)).IsoRelEnds ((cylinder M).tensor (cylinder N)) := by
  refine isoRelEnds_of_map (hasEnds_cylinder _) injective_tensorMap.injOn ?_
    (fun u hu => ?_) fun u hu => ?_
  · show _ = (prism (M.tensor N).complex).map tensorMap
    rw [prism_tensor, StratifiedComplex.map_union injective_tensorMap.injOn,
      map_map (injective_levelMap fun a b h => by omega).injOn
        injective_tensorMap.injOn,
      map_map (injective_levelMap fun a b h => by omega).injOn
        injective_tensorMap.injOn,
      show (tensorMap ∘ levelMap (2 * ·)) = (2 * ·) from funext tensorMap_level_even,
      show (tensorMap ∘ levelMap (2 * · + 1)) = (2 * · + 1) from funext tensorMap_level_odd]
    rfl
  all_goals rcases mem_vertices_tensor M N u hu with ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩ <;>
    simp only [tensor, cylinder, tensorMap, Nat.mul_mod_right, Nat.mul_div_cancel_left _ two_pos,
      Nat.mul_add_mod_self_left,
      Nat.mul_add_div two_pos, Nat.reduceMod, Nat.reduceDiv, add_zero, one_ne_zero, if_true,
          if_false, Prebordism.complex_mk, Prebordism.inMap_mk, Prebordism.outMap_mk] <;> omega

theorem tensor_complex (W : Prebordism M N) (V : Prebordism M' N') :
    (W.tensor V).complex = (W.complex.map (2 * ·)).union (V.complex.map (2 * · + 1)) :=
  rfl

/-- Gluing and disjoint union interchange. -/
theorem isoRelEnds_tensor_comp {W : Prebordism M N} {V : Prebordism N P}
    {W' : Prebordism M' N'} {V' : Prebordism N' P'} (hW : W.HasEnds) (hV : V.HasEnds)
    (hW' : W'.HasEnds) (hV' : V'.HasEnds) :
    ((W.tensor W').comp (V.tensor V')).IsoRelEnds ((W.comp V).tensor (W'.comp V')) := by
  have hWW := hW.tensor hW'
  have hVV := hV.tensor hV'
  have ev : StrictMono fun x : ℕ => 2 * x := fun a b h => by simp only; omega
  have od : StrictMono fun x : ℕ => 2 * x + 1 := fun a b h => by simp only; omega
  refine isoRelEnds_of_map (hWW.comp hVV) injective_tensorMap.injOn ?_
    (fun u hu => ?_) fun u hu => ?_
  · have i1 : Function.Injective fun x : ℕ => 3 * x := fun a b h => by simp only at h; omega
    have i2 : Function.Injective fun x : ℕ => 3 * x + 2 := fun a b h => by simp only at h; omega
    have hr : ∀ S, Set.InjOn tensorMap S := fun _ => injective_tensorMap.injOn
    have hWi : ((W.tensor W').complex.map (3 * ·)).map tensorMap =
        ((W.complex.map (3 * ·)).map (2 * ·)).union
          ((W'.complex.map (3 * ·)).map (2 * · + 1)) := by
      rw [tensor_complex, StratifiedComplex.map_union i1.injOn,
        StratifiedComplex.map_union (hr _), map_map (injOn_two_mul _) i1.injOn,
        map_map (injOn_two_mul_add_one _) i1.injOn, map_map (i1.comp ev.injective).injOn (hr _),
        map_map (i1.comp od.injective).injOn (hr _), map_map i1.injOn (injOn_two_mul _),
        map_map i1.injOn (injOn_two_mul_add_one _)]
      congr 2 <;>
      · funext x
        simp only [Function.comp_apply, tensorMap]
        omega
    have hVi : ((V.tensor V').complex.map (3 * · + 2)).map tensorMap =
        ((V.complex.map (3 * · + 2)).map (2 * ·)).union
          ((V'.complex.map (3 * · + 2)).map (2 * · + 1)) := by
      rw [tensor_complex, StratifiedComplex.map_union i2.injOn,
        StratifiedComplex.map_union (hr _), map_map (injOn_two_mul _) i2.injOn,
        map_map (injOn_two_mul_add_one _) i2.injOn, map_map (i2.comp ev.injective).injOn (hr _),
        map_map (i2.comp od.injective).injOn (hr _), map_map i2.injOn (injOn_two_mul _),
        map_map i2.injOn (injOn_two_mul_add_one _)]
      congr 2 <;>
      · funext x
        simp only [Function.comp_apply, tensorMap]
        omega
    have hc := injOn_collarMap hWW hVV
    have hCe : Set.InjOn (collarMap (W.tensor W') (V.tensor V'))
        ((prism N.complex).map (levelMap (2 * ·))).vertices :=
      hc.mono (by rw [prism_tensor, vertices_union]; exact Set.subset_union_left)
    have hCo : Set.InjOn (collarMap (W.tensor W') (V.tensor V'))
        ((prism N'.complex).map (levelMap (2 * · + 1))).vertices :=
      hc.mono (by rw [prism_tensor, vertices_union]; exact Set.subset_union_right)
    have hCi : ((prism (N.tensor N').complex).map
          (collarMap (W.tensor W') (V.tensor V'))).map tensorMap =
        (((prism N.complex).map (collarMap W V)).map (2 * ·)).union
          (((prism N'.complex).map (collarMap W' V')).map (2 * · + 1)) := by
      rw [vertices_map (injective_levelMap ev).injOn] at hCe
      rw [vertices_map (injective_levelMap od).injOn] at hCo
      rw [prism_tensor] at hc ⊢
      rw [vertices_union] at hc
      rw [StratifiedComplex.map_union hc, map_map (injective_levelMap ev).injOn hCe,
        map_map (injective_levelMap od).injOn hCo, StratifiedComplex.map_union (hr _),
        map_map (hCe.comp (injective_levelMap ev).injOn (Set.mapsTo_image _ _)) (hr _),
        map_map (hCo.comp (injective_levelMap od).injOn (Set.mapsTo_image _ _)) (hr _),
        map_map (injOn_collarMap hW hV) (injOn_two_mul _),
        map_map (injOn_collarMap hW' hV') (injOn_two_mul_add_one _)]
      congr 2 <;>
      · funext p
        simp only [Function.comp_apply]
        rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h <;>
        · simp only [collarMap, tensor, tensorMap, levelMap, h, Prebordism.inMap_mk,
            Prebordism.outMap_mk]
          have hp : (3 * (2 * (p / 3)) + p % 3) / 3 = 2 * (p / 3) := by omega
          have hp' : (3 * (2 * (p / 3) + 1) + p % 3) / 3 = 2 * (p / 3) + 1 := by omega
          simp only [h] at hp hp'
          simp [hp, hp', show ∀ k, (2 * k + 1) / 2 = k by omega,
            show ∀ k, (2 * k + 1) % 2 = 1 by omega,
            Nat.add_mod]
          try omega
    have hd : ∀ (A B : StratifiedComplex D.Label 0),
        (A.map (2 * ·)).union (B.map (2 * · + 1)) = (B.map (2 * · + 1)).union (A.map (2 * ·)) :=
      fun A B => StratifiedComplex.union_comm
        (fun s h h' => absurd h' (not_mem_faces_of_disjoint (disjoint_map_two A B) h))
        fun s h h' => absurd h'.mem_faces (not_mem_faces_of_disjoint
          (disjoint_map_two A B) h.mem_faces)
    -- moving a part of even vertices past one of odd ones
    have shuffle : ∀ (A₁ A₂ B₁ B₂ : StratifiedComplex D.Label 0),
        ((A₁.map (2 * ·)).union (B₁.map (2 * · + 1))).union
          ((A₂.map (2 * ·)).union (B₂.map (2 * · + 1))) =
        ((A₁.map (2 * ·)).union (A₂.map (2 * ·))).union
          ((B₁.map (2 * · + 1)).union (B₂.map (2 * · + 1))) := fun A₁ A₂ B₁ B₂ => by
      simp only [StratifiedComplex.union_assoc]
      rw [← StratifiedComplex.union_assoc (B₁.map (2 * · + 1)), ← hd A₂ B₁,
        StratifiedComplex.union_assoc]
    rw [comp_complex, StratifiedComplex.map_union (hr _), StratifiedComplex.map_union (hr _),
      hWi, hCi, hVi, shuffle, ← StratifiedComplex.map_union (injOn_two_mul _),
      ← StratifiedComplex.map_union (injOn_two_mul_add_one _), shuffle,
      ← StratifiedComplex.map_union (injOn_two_mul _),
      ← StratifiedComplex.map_union (injOn_two_mul_add_one _)]
    rfl
  · rcases mem_vertices_tensor M M' u hu with ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩ <;>
      simp only [comp, tensor, tensorMap, Nat.mul_mod_right, Nat.mul_div_cancel_left _ two_pos,
        Nat.mul_add_mod_self_left,
      Nat.mul_add_div two_pos, Nat.reduceMod, Nat.reduceDiv, add_zero, one_ne_zero, if_true,
          if_false, Prebordism.complex_mk, Prebordism.inMap_mk, Prebordism.outMap_mk] <;> omega
  · rcases mem_vertices_tensor P P' u hu with ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩ <;>
      simp only [comp, tensor, tensorMap, Nat.mul_mod_right, Nat.mul_div_cancel_left _ two_pos,
        Nat.mul_add_mod_self_left,
      Nat.mul_add_div two_pos, Nat.reduceMod, Nat.reduceDiv, add_zero, one_ne_zero, if_true,
          if_false, Prebordism.complex_mk, Prebordism.inMap_mk, Prebordism.outMap_mk] <;> omega

/-- Disjoint union respects isomorphism relative to the ends. -/
theorem IsoRelEnds.tensor {W W₁ : Prebordism M N} {V V₁ : Prebordism M' N'}
    (h : W.IsoRelEnds W₁) (h' : V.IsoRelEnds V₁) : (W.tensor V).IsoRelEnds (W₁.tensor V₁) := by
  obtain ⟨a, hai, hao⟩ := h
  obtain ⟨b, hbi, hbo⟩ := h'
  obtain ⟨a', ha⟩ := exists_fixes_map a (injOn_two_mul _) (injOn_two_mul _)
  obtain ⟨b', hb⟩ := exists_fixes_map b (injOn_two_mul_add_one _) (injOn_two_mul_add_one _)
  obtain ⟨u, hu⟩ := exists_fixes_union (B := ∅) (f := id) (g := id)
    (MeetAlong.of_disjoint (disjoint_map_two _ _)) (MeetAlong.of_disjoint (disjoint_map_two _ _))
    a' b' (fun _ h => absurd h (Set.notMem_empty _)) (fun _ h => absurd h (Set.notMem_empty _))
  have key : ∀ {X Y : DefectObj D} {g g₁ h h₁ : ℕ → ℕ},
      a.Fixes X.complex.faces g g₁ → b.Fixes Y.complex.faces h h₁ →
      u.Fixes (X.tensor Y).complex.faces
        (fun v => if v % 2 = 0 then 2 * g (v / 2) else 2 * h (v / 2) + 1)
        (fun v => if v % 2 = 0 then 2 * g₁ (v / 2) else 2 * h₁ (v / 2) + 1) := by
    intro X Y g g₁ h h₁ hx hy s hs w h0 h1
    rcases (faces_union (X.complex.map (2 * ·)) (Y.complex.map (2 * · + 1))).subset hs with hs | hs
    · rw [faces_map_eq_image (injOn_two_mul _)] at hs
      exact Iso.Fixes.image (r := fun v => 2 * v)
        (m := fun v => if v % 2 = 0 then 2 * g (v / 2) else 2 * h (v / 2) + 1)
        (m' := fun v => if v % 2 = 0 then 2 * g₁ (v / 2) else 2 * h₁ (v / 2) + 1)
          (((hu _ _ _ (Or.inl (ha _ _ _ hx)))).congr
        (fun t _ v _ => (ite_two_mul g h v).symm) fun t _ v _ => (ite_two_mul g₁ h₁ v).symm)
        (fun t _ => injOn_two_mul _) s hs w h0 h1
    · rw [faces_map_eq_image (injOn_two_mul_add_one _)] at hs
      exact Iso.Fixes.image (r := fun v => 2 * v + 1)
        (m := fun v => if v % 2 = 0 then 2 * g (v / 2) else 2 * h (v / 2) + 1)
        (m' := fun v => if v % 2 = 0 then 2 * g₁ (v / 2) else 2 * h₁ (v / 2) + 1)
          (((hu _ _ _ (Or.inr (hb _ _ _ hy)))).congr
        (fun t _ v _ => (ite_two_mul_add_one g h v).symm)
        fun t _ v _ => (ite_two_mul_add_one g₁ h₁ v).symm)
        (fun t _ => injOn_two_mul_add_one _) s hs w h0 h1
  exact ⟨u, key hai hbi, key hao hbo⟩

/-- The collared disjoint union is the disjoint union of the collared parts. -/
theorem isoRelEnds_collared_tensor {W : Prebordism M N} {V : Prebordism M' N'} (hW : W.HasEnds)
    (hV : V.HasEnds) : (W.tensor V).collared.IsoRelEnds (W.collared.tensor V.collared) := by
  have hM := hasEnds_cylinder M
  have hM' := hasEnds_cylinder M'
  have hN := hasEnds_cylinder N
  have hN' := hasEnds_cylinder N'
  have hT := hW.tensor hV
  have hA := hasEnds_cylinder (M.tensor M')
  have hB := hasEnds_cylinder (N.tensor N')
  have h1 : ((cylinder (M.tensor M')).comp (W.tensor V)).IsoRelEnds
      (((cylinder M).comp W).tensor ((cylinder M').comp V)) :=
    (IsoRelEnds.comp hA (hM.tensor hM') hT hT (isoRelEnds_tensor_cylinder M M') (.refl hT)).trans
      (isoRelEnds_tensor_comp hM hW hM' hV)
  exact (IsoRelEnds.comp (hA.comp hT) ((hM.comp hW).tensor (hM'.comp hV)) hB (hN.tensor hN') h1
    (isoRelEnds_tensor_cylinder N N')).trans
    (isoRelEnds_tensor_comp (hM.comp hW) hN (hM'.comp hV) hN')

/-- Disjoint union respects the relation. -/
theorem CollarEquiv.tensor {W W₁ : Prebordism M N} {V V₁ : Prebordism M' N'} (hW : W.HasEnds)
    (hW₁ : W₁.HasEnds) (hV : V.HasEnds) (hV₁ : V₁.HasEnds) (h : W.CollarEquiv W₁)
    (h' : V.CollarEquiv V₁) : (W.tensor V).CollarEquiv (W₁.tensor V₁) :=
  (isoRelEnds_collared_tensor hW hV).trans
    ((IsoRelEnds.tensor h h').trans (isoRelEnds_collared_tensor hW₁ hV₁).symm)

/-- The disjoint union of two renumbering cylinders is one. -/
theorem renumber_tensor_renumber_collarEquiv {f g h : ℕ → ℕ}
    (hf : Set.InjOn f M.complex.vertices) (hN : N.complex = M.complex.map f)
    (hg : Set.InjOn g M'.complex.vertices) (hN' : N'.complex = M'.complex.map g)
    (hh : Set.InjOn h (M.tensor M').complex.vertices)
    (hT : (N.tensor N').complex = (M.tensor M').complex.map h)
    (he : ∀ v ∈ M.complex.vertices, h (2 * v) = 2 * f v)
    (ho : ∀ v ∈ M'.complex.vertices, h (2 * v + 1) = 2 * g v + 1) :
    ((renumber M N f).tensor (renumber M' N' g)).CollarEquiv
      (renumber (M.tensor M') (N.tensor N') h) := by
  have hR := HasEnds.renumber hh hT
  have hL := (HasEnds.renumber hf hN).tensor (HasEnds.renumber hg hN')
  refine (CollarEquiv.of_iso hR hL ?_).symm
  have h1 := IsoRelEnds.twistOut (isoRelEnds_tensor_cylinder M M') hh hT
  refine (renumber_eq_twistOut _ _ h ▸ h1).trans (isoRelEnds_of_eqOn
    (((hasEnds_cylinder M).tensor (hasEnds_cylinder M')).twistOut hh hT) rfl (fun _ _ => rfl)
    fun p hp => ?_)
  obtain ⟨u, hu, rfl⟩ := exists_eq_of_mem_vertices hh hT hp
  simp only [twistOut, hh.leftInvOn_invFunOn hu, Prebordism.outMap_mk]
  rcases mem_vertices_tensor M M' u hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · rw [he v hv]
    simp only [tensor, renumber, cylinder, Nat.mul_mod_right, Nat.mul_div_cancel_left _ two_pos,
      if_true, hf.leftInvOn_invFunOn hv, Prebordism.complex_mk, Prebordism.inMap_mk,
          Prebordism.outMap_mk]
  · rw [ho v hv]
    simp only [tensor, renumber, cylinder, Nat.mul_add_mod_self_left, Nat.mul_add_div two_pos,
      Nat.reduceMod, Nat.reduceDiv, add_zero, one_ne_zero, if_false, hg.leftInvOn_invFunOn hv,
          Prebordism.complex_mk, Prebordism.inMap_mk, Prebordism.outMap_mk]

end Prebordism

end DefectTQFT

end
