import Canon.Lemmas.FurtherProofs.BlobGluing.RelativeRows

/-!
# Quasi-isomorphisms of total complexes

A map of bicomplexes of modules in two degrees `(q, m)` of natural numbers that is a
quasi-isomorphism for every first degree `q` gives a quasi-isomorphism of total complexes. An
element of total degree `n` has components for `q ≤ n` only, so a cycle of the mapping cone can be
moved to smaller and smaller `q` until none is left.

## Main results

* `ComplementaryLemmas.quasiIso_iff_relative`: quasi-isomorphisms on elements.
* `ComplementaryLemmas.quasiIso_total_map`: quasi-isomorphisms of total complexes.
-/

open CategoryTheory Limits HomologicalComplex₂ FieldTheoryResults.BlobGluing FurtherProofs.BlobGluing

universe v u

noncomputable section

namespace ComplementaryLemmas

variable {R : Type u} [CommRing R]

/-- A map of chain complexes of modules is a quasi-isomorphism exactly when every cycle of its
mapping cone is a boundary. -/
theorem quasiIso_iff_relative {X Y : ChainComplex (ModuleCat.{v} R) ℕ} (f : X ⟶ Y) : QuasiIso f ↔
    (∀ y, ∃ x' y', f.f 0 x' + Y.d 1 0 y' = y) ∧
      ∀ n x y, X.d n (n - 1) x = 0 → f.f n x = Y.d (n + 1) n y →
        ∃ x' y', X.d (n + 1) n x' = x ∧ f.f (n + 1) x' + Y.d (n + 2) (n + 1) y' = y := by
  have hiff (n : ℕ) := HomologicalComplex.moduleCat_quasiIsoAt_iff f (n + 1) n (n - 1) (by simp)
    (by rcases n with _ | n <;> simp)
  have comm (i j : ℕ) (x : X.X i) : Y.d i j (f.f i x) = f.f j (X.d i j x) :=
    congr($(f.comm i j) x)
  rw [quasiIso_iff]
  refine ⟨fun h => ⟨fun y => ?_, fun n x y hx hxy => ?_⟩, fun ⟨h0, h⟩ n => (hiff n).2 ⟨?_, ?_⟩⟩
  · obtain ⟨x, w, -, hw⟩ := ((hiff 0).1 (h 0)).1 y (by simp)
    exact ⟨x, w, hw.symm⟩
  · obtain ⟨x₀, rfl⟩ := ((hiff n).1 (h n)).2 x y hx hxy
    obtain ⟨z, w, hz, hw⟩ := ((hiff (n + 1)).1 (h (n + 1))).1 (y - f.f (n + 1) x₀) (by
      change Y.d (n + 1) n _ = 0
      rw [map_sub, comm, hxy, sub_self])
    exact ⟨x₀ + z, w, by
      rw [map_add, show X.d (n + 1) n z = 0 from hz, add_zero], by
      rw [map_add, add_assoc, ← hw, add_sub_cancel]⟩
  · intro z hz
    rcases n with _ | n
    · obtain ⟨x, w, hw⟩ := h0 z
      exact ⟨x, w, by simp, hw.symm⟩
    · obtain ⟨x, w, hx, hw⟩ := h n 0 z (map_zero _) ((map_zero _).trans hz.symm)
      exact ⟨x, w, hx, hw.symm⟩
  · intro x w hx hw
    obtain ⟨x', -, hx', -⟩ := h n x w hx hw
    exact ⟨x', hx'.symm⟩

variable {K L : HomologicalComplex₂ (ModuleCat.{v} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
  [K.HasTotal (ComplexShape.down ℕ)] [L.HasTotal (ComplexShape.down ℕ)] (φ : K ⟶ L)

/-- A map of bicomplexes acts on the components. -/
theorem rowComponent_map (n q m : ℕ) (x : (K.total (ComplexShape.down ℕ)).X n) :
    rowComponent L n q m ((total.map φ (ComplexShape.down ℕ)).f n x) =
      (φ.f q).f m (rowComponent K n q m x) := by
  have e : (total.map φ (ComplexShape.down ℕ)).f n ≫ rowComponent L n q m =
      rowComponent K n q m ≫ (φ.f q).f m := by
    refine total.hom_ext _ fun i j hij => ?_
    simp only [rowComponent, ιTotal_map_assoc, ι_totalDesc, ι_totalDesc_assoc]
    by_cases h : i = q ∧ j = m
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · simp [dif_neg h]
  exact congr($e x)

/-- **Quasi-isomorphisms of total complexes.** A map of bicomplexes of modules that is a
quasi-isomorphism for every first degree is one on the total complexes. -/
theorem quasiIso_total_map (h : ∀ q, QuasiIso (φ.f q)) :
    QuasiIso (total.map φ (ComplexShape.down ℕ)) := by
  have hφ (q : ℕ) := (quasiIso_iff_relative (φ.f q)).1 (h q)
  set f := total.map φ (ComplexShape.down ℕ)
  have comm (i j : ℕ) (x) : (L.total (.down ℕ)).d i j (f.f i x) =
      f.f j ((K.total (.down ℕ)).d i j x) := congr($(f.comm i j) x)
  have dd {M : HomologicalComplex₂ (ModuleCat.{v} R) (.down ℕ) (.down ℕ)} [M.HasTotal (.down ℕ)]
      (i j l : ℕ) (x) : (M.total (.down ℕ)).d j l ((M.total (.down ℕ)).d i j x) = 0 :=
    congr($((M.total (.down ℕ)).d_comp_d i j l) x)
  have key (a : ℕ) : ∀ n x y, (∀ q m, q + m = n → a ≤ q → rowComponent K n q m x = 0) →
      (∀ q m, q + m = n + 1 → a ≤ q → rowComponent L (n + 1) q m y = 0) →
      (K.total (.down ℕ)).d n (n - 1) x = 0 → f.f n x = (L.total (.down ℕ)).d (n + 1) n y →
      ∃ x' y', (K.total (.down ℕ)).d (n + 1) n x' = x ∧
        f.f (n + 1) x' + (L.total (.down ℕ)).d (n + 2) (n + 1) y' = y := by
    induction a with
    | zero =>
      intro n x y hx hy _ _
      obtain rfl := eq_zero_of_rowComponent K x fun q m h => hx q m h q.zero_le
      obtain rfl := eq_zero_of_rowComponent L y fun q m h => hy q m h q.zero_le
      exact ⟨0, 0, map_zero _, by simp⟩
    | succ a ih =>
      intro n x y hx hy hdx hxy
      -- it is enough to remove the components of first degree `a`
      suffices hs : ∃ u w, (∀ q m, q + m = n → a ≤ q →
          rowComponent K n q m (x - (K.total (.down ℕ)).d (n + 1) n u) = 0) ∧
          ∀ q m, q + m = n + 1 → a ≤ q → rowComponent L (n + 1) q m
            (y - f.f (n + 1) u - (L.total (.down ℕ)).d (n + 2) (n + 1) w) = 0 by
        obtain ⟨u, w, hu, hw⟩ := hs
        obtain ⟨x', y', hx', hy'⟩ := ih n _ _ hu hw (by rw [map_sub, hdx, dd, sub_zero])
          (by rw [map_sub, map_sub, map_sub, hxy, comm, dd, sub_zero])
        exact ⟨x' + u, y' + w, by rw [map_add, hx', sub_add_cancel], by
          rw [map_add, map_add, add_add_add_comm, hy']
          abel⟩
      rcases lt_or_ge (n + 1) a with ha | ha
      · exact ⟨0, 0, fun q m h hq => by omega, fun q m h hq => by omega⟩
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ha
      -- the sign of the second differential
      have hε (m : ℕ) : ComplexShape.ε₂ (.down ℕ) (.down ℕ) (.down ℕ) (a, m) = (-1) ^ a := rfl
      have hε₂ {M : Type v} [AddCommGroup M] (z : M) :
          ((-1) ^ a : ℤˣ) • ((-1) ^ a : ℤˣ) • z = z := by
        rw [smul_smul, Int.units_mul_self, one_smul]
      obtain ⟨u, w, hu, hw⟩ : ∃ u w, (∀ l, a + l = n → (K.X a).d m l u = rowComponent K n a l x) ∧
          (φ.f a).f m u + (L.X a).d (m + 1) m w =
            ((-1) ^ a : ℤˣ) • rowComponent L (n + 1) a m y := by
        rcases m with _ | m
        · obtain ⟨u, w, h⟩ := (hφ a).1 (((-1) ^ a : ℤˣ) • rowComponent L (n + 1) a 0 y)
          exact ⟨u, w, fun l hl => by omega, h⟩
        · obtain ⟨u, w, hu, hw⟩ := (hφ a).2 m (rowComponent K n a m x)
            (((-1) ^ a : ℤˣ) • rowComponent L (n + 1) a (m + 1) y) (by
              rcases m with _ | m
              · simp
              obtain rfl : n = a + m + 1 := by omega
              have h0 := rowComponent_d K rfl x
              rw [show (K.total (.down ℕ)).d (a + m + 1) (a + m) x = 0 from hdx, map_zero,
                hx (a + 1) m (by omega) le_rfl, map_zero, smul_zero, zero_add] at h0
              exact (smul_eq_zero_iff_eq _).1 h0.symm) (by
              have h0 := congr(rowComponent L n a m $hxy)
              rw [rowComponent_map, rowComponent_d L (by omega),
                hy (a + 1) m (by omega) le_rfl, map_zero, smul_zero, zero_add, hε] at h0
              rw [h0, Units.smul_def, Units.smul_def, map_zsmul])
          refine ⟨u, w, fun l hl => ?_, hw⟩
          obtain rfl : l = m := by omega
          exact hu
      refine ⟨K.ιTotal (.down ℕ) a m (n + 1) hm.symm (((-1) ^ a : ℤˣ) • u),
        L.ιTotal (.down ℕ) a (m + 1) (n + 2) (congrArg (· + 1) hm.symm) w, fun q l hl hq => ?_,
        fun q l hl hq => ?_⟩
      · rw [map_sub]
        rcases hq.lt_or_eq with hq | rfl
        · rw [hx q l hl hq, rowComponent_d_of_lt K _ (by omega), sub_zero]
        · obtain rfl : m = l + 1 := by omega
          rw [rowComponent_d_self K hl, hε, Units.smul_def, Units.smul_def, map_zsmul,
            ← Units.smul_def, ← Units.smul_def, hε₂, hu l hl, sub_self]
      · rw [map_sub, map_sub, rowComponent_map]
        rcases hq.lt_or_eq with hq | rfl
        · rw [hy q l hl hq, rowComponent_ne K _ (by omega), rowComponent_d_of_lt L _ (by omega),
            map_zero, sub_zero, sub_zero]
        · obtain rfl : l = m := by omega
          rw [rowComponent_self, rowComponent_d_self L hl, hε, sub_sub, Units.smul_def,
            map_zsmul, ← Units.smul_def, ← smul_add, hw, hε₂, sub_self]
  refine (quasiIso_iff_relative f).2 ⟨fun y => ?_, fun n x y hx hxy => key (n + 2) n x y
    (fun q m h hq => by omega) (fun q m h hq => by omega) hx hxy⟩
  obtain ⟨u, w, h⟩ := (hφ 0).1 (rowComponent L 0 0 0 y)
  refine ⟨K.ιTotal (.down ℕ) 0 0 0 rfl u, L.ιTotal (.down ℕ) 0 1 1 rfl w, sub_eq_zero.1 <|
    eq_zero_of_rowComponent L _ fun q m hqm => ?_⟩
  obtain ⟨rfl, rfl⟩ : q = 0 ∧ m = 0 := by omega
  rw [map_sub, map_add, rowComponent_map, rowComponent_self, ← h, add_sub_add_left_eq_sub]
  exact sub_eq_zero.2 ((rowComponent_d_self L hqm w).trans (one_smul ℤˣ _))

end ComplementaryLemmas

end
