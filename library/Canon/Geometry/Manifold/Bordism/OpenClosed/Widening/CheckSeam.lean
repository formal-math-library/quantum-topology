import Canon.Geometry.Manifold.Bordism.OpenClosed

open Set

universe u v

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- At an interval `j` of `C_y` (`n'_j = 1`), `P : x → y` equips some `φ` with
`(γ₊'(j), γ₋'(j))` and `Q : y → z` equips some `ψ` with `(γ₋'(j), γ₊'(j))`: the pairing of
colours that the interval gluing rule of §3.2.2 asks of the two sides.
Catalogue: qt-def-category-of-open-closed-cobordisms-2. -/
theorem OpenClosedObject.HomRep.equips_seam {S : Type v} {x y z : OpenClosedObject S}
    (P : OpenClosedObject.HomRep.{u} x y) (Q : OpenClosedObject.HomRep.{u} y z)
    (j : Fin y.length) (hj : y.seq j = 1) :
    ∃ (a b : S) (φ : unitInterval → P.cob.carrier) (ψ : unitInterval → Q.cob.carrier),
      y.colourPlus j = some a ∧ y.colourMinus j = some b ∧
        (∃ h₁ h₀, P.cob.colouring (.mk ⟨φ 1, h₁⟩) = a ∧ P.cob.colouring (.mk ⟨φ 0, h₀⟩) = b) ∧
        ∃ h₁ h₀, Q.cob.colouring (.mk ⟨ψ 1, h₁⟩) = b ∧ Q.cob.colouring (.mk ⟨ψ 0, h₀⟩) = a := by
  obtain ⟨a, b, ha, hb, φ, hφ, -⟩ := P.equips_target j hj
  obtain ⟨a', b', ha', hb', ψ, hψ, -⟩ := Q.equips_source j hj
  obtain rfl : a' = a := Option.some_injective _ (ha'.symm.trans ha)
  obtain rfl : b' = b := Option.some_injective _ (hb'.symm.trans hb)
  exact ⟨a', b', φ, ψ, ha, hb, hφ, hψ⟩

/-- The seam of a composite at the right end: with `f`, `g` the restrictions of `Φ_P`, `Φ_Q` to
`C_y`, the glued point `(j + 5/4, 0)` of an interval of `C_y` has colour `γ₊(j)` on both sides.
Catalogue: qt-def-category-of-open-closed-cobordisms-2. -/
theorem OpenClosedObject.HomRep.colouring_seam_colourPlus {S : Type v}
    {x y z : OpenClosedObject S}
    (P : OpenClosedObject.HomRep.{u} x y) (Q : OpenClosedObject.HomRep.{u} y z)
    {f : stdOneManifold 0 y.seq → P.cob.carrier} {g : stdOneManifold 0 y.seq → Q.cob.carrier}
    (hf : ∀ p hp hq, f ⟨p, hp⟩ = P.chart ⟨p + !₂[(x.length : ℝ), 0], hq⟩)
    (hg : ∀ p hp hq, g ⟨p, hp⟩ = Q.chart ⟨p, hq⟩) (j : Fin y.length) (hj : y.seq j = 1)
    {a : S} (ha : y.colourPlus j = some a)
    (hp : !₂[((j : ℕ) : ℝ) + 5 / 4, 0] ∈ stdOneManifold 0 y.seq)
    (hM : f ⟨_, hp⟩ ∈ P.cob.faces.face 1) (hN : g ⟨_, hp⟩ ∈ Q.cob.faces.face 1) :
    P.cob.colouring (.mk ⟨_, hM⟩) = a ∧ Q.cob.colouring (.mk ⟨_, hN⟩) = a := by
  have key : ∀ {C : OpenClosedCobordism.{u} S} {p q : C.carrier} (h : p = q)
      (hp : p ∈ C.faces.face 1) (hq : q ∈ C.faces.face 1),
      C.colouring (.mk ⟨p, hp⟩) = C.colouring (.mk ⟨q, hq⟩) := by
    intro C p q h hp hq
    subst h
    rfl
  constructor
  · obtain ⟨a', b', ha', -, φ, ⟨h₁, -, hca, -⟩, hφc⟩ := P.equips_target j hj
    obtain rfl : a' = a := Option.some_injective _ (ha'.symm.trans ha)
    have e : !₂[((j : ℕ) : ℝ) + 5 / 4, 0] + !₂[(x.length : ℝ), 0] =
        !₂[(x.length : ℝ) + (j : ℕ) + 3 / 4 + ((1 : unitInterval) : ℝ) / 2, 0] := by
      ext k
      fin_cases k
      · simp
        ring
      · simp
    have hq : !₂[(x.length : ℝ) + (j : ℕ) + 3 / 4 + ((1 : unitInterval) : ℝ) / 2, 0] ∈
        x.blackBoundary y := by
      refine Or.inr (mem_iUnion.2 ⟨j, ?_⟩)
      rw [if_neg (by rw [hj]; decide)]
      refine ⟨by simp, ?_⟩
      simp only [mem_Icc, Matrix.cons_val_zero]
      constructor <;> simp <;> linarith
    have hfp : f ⟨_, hp⟩ = φ 1 :=
      (hf _ hp (e ▸ hq)).trans ((congrArg P.chart (Subtype.ext e)).trans (hφc 1 hq).symm)
    exact (key hfp hM h₁).trans hca
  · obtain ⟨a', b', ha', -, φ, ⟨-, h₀, -, hca⟩, hφc⟩ := Q.equips_source j hj
    obtain rfl : a' = a := Option.some_injective _ (ha'.symm.trans ha)
    have hq : !₂[((j : ℕ) : ℝ) + 5 / 4, 0] ∈ y.blackBoundary z := Or.inl hp
    have e : !₂[((j : ℕ) : ℝ) + 5 / 4 - ((0 : unitInterval) : ℝ) / 2, 0] =
        !₂[((j : ℕ) : ℝ) + 5 / 4, 0] := by
      ext k
      fin_cases k <;> simp
    have hgp : g ⟨_, hp⟩ = φ 0 :=
      (hg _ hp hq).trans ((congrArg Q.chart (Subtype.ext e.symm)).trans (hφc 0 (e ▸ hq)).symm)
    exact (key hgp hN h₀).trans hca
