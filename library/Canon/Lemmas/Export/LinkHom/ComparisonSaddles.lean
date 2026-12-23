/-
The signs of the edges of the two cubes of a link diagram, and comparisons up to units.
-/
import Canon.Lemmas.Export.LinkHom.FormalComparison

/-!
# Comparisons from isomorphisms that respect saddles up to units

The edges of the formal cube of a link diagram carry the signs of the earlier crossings with their
`1`-smoothing, those of the disoriented cube the signs of the later crossings resolved in the
disoriented way.  The two rules differ by signs of the states, so comparisons are, up to these
signs, the isomorphisms that carry saddles to saddles.  It is enough that they carry each saddle
to a unit multiple of a saddle.

## Main results

* `Export.comm_iff_saddle`: signed edges go to signed edges exactly if saddles go to saddles.
* `Export.exists_units_of_cubes`: sprinkling units.
* `Export.exists_comparison_of_units`: comparisons from isomorphisms that respect saddles up to
  units.
-/

noncomputable section

open CategoryTheory BarNatan ClarkMorrisonWalker

namespace Diagram.PD

variable (D : PD) (o : D.Orientation)

/-- The sign of a state: `-1` to the number of the pairs of a crossing with its `1`-smoothing and a
later crossing resolved in the disoriented way. -/
def orderSign (s : D.State) : ℤˣ :=
  ∏ x : D.Crossing, if s x = true then (-1) ^ D.laterDisoriented o s x else 1

/-- Along an edge the sign of the state changes by those of the edge in the two cubes. -/
theorem orderSign_update (s : D.State) (c : D.Crossing) (hc : s c = false) :
    (D.orderSign o (Function.update s c true) : ℤ) = (-1) ^ D.laterDisoriented o s c *
      (cubeSign Fin.instLinearOrder s (Function.update s c true) * D.orderSign o s) := by
  have h := fun x => D.pow_laterDisoriented_update o ℤ s x c hc
  have hs : (-1 : ℤ) ^ (Finset.univ.filter fun i : D.Crossing => s i = true ∧ i < c).card =
      ∏ x ∈ Finset.univ.erase c, if s x = true ∧ x < c then -1 else 1 := by
    rw [← Finset.prod_const, Finset.prod_filter, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c),
      if_neg (by simp), one_mul]
  have hcoe : ∀ t : D.State, (D.orderSign o t : ℤ) =
      ∏ x : D.Crossing, if t x = true then (-1) ^ D.laterDisoriented o t x else 1 := fun t => by
    simp only [orderSign, Units.coe_prod, apply_ite Units.val, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
  rw [cubeSign_update Fin.instLinearOrder hc, hcoe, hcoe,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ c),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ c), Function.update_self, if_pos rfl, if_neg (by
      simp [hc]), one_mul, h, if_neg (lt_irrefl c), one_mul, hs, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun x hx => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hx), h]
  by_cases h₁ : s x = true <;> by_cases h₂ : x < c <;> simp [h₁, h₂]

end Diagram.PD

namespace Export

variable {R : Type} [CommRing R] {ω : Rˣ} {X : OrientedTangleDiagram []}

section Cubes

/-- Units on the edges of a cube that agree along the two ways round each square come from units at
the vertices. -/
theorem exists_vertexUnits {G : Type*} [CommGroup G] : ∀ {n : ℕ}
    (u : (Fin n → Bool) → (Fin n → Bool) → G)
    (_ : ∀ s s₁ s₂ t, IsCubeEdge s s₁ → IsCubeEdge s₁ t → IsCubeEdge s s₂ → IsCubeEdge s₂ t →
      u s s₁ * u s₁ t = u s s₂ * u s₂ t),
    ∃ v : (Fin n → Bool) → G, ∀ s t, IsCubeEdge s t → v t * u s t = v s := by
  intro n
  induction n with
  | zero => exact fun u _ => ⟨1, fun s t h => by
      obtain ⟨c, -⟩ := h.exists_update
      exact c.elim0⟩
  | succ n ih =>
    intro u hu
    have e₁ : ∀ (b : Bool) (s : Fin n → Bool) (c : Fin n), s c = false →
        IsCubeEdge (Fin.cons b s : Fin (n + 1) → Bool)
          (Fin.cons b (Function.update s c true) : Fin (n + 1) → Bool) := fun b s c hc => by
      rw [Fin.cons_update]
      exact isCubeEdge_update (by simpa using hc)
    have e₀ : ∀ s : Fin n → Bool, IsCubeEdge (Fin.cons false s : Fin (n + 1) → Bool)
        (Fin.cons true s : Fin (n + 1) → Bool) := fun s => by
      have h := isCubeEdge_update (s := (Fin.cons false s : Fin (n + 1) → Bool)) (c := 0) rfl
      rwa [Fin.update_cons_zero] at h
    obtain ⟨v, hv⟩ := ih (fun s t => u (Fin.cons false s) (Fin.cons false t))
      fun s s₁ s₂ t h₁ h₁' h₂ h₂' => by
        obtain ⟨c, hc, rfl⟩ := h₁.exists_update
        obtain ⟨d, hd, rfl⟩ := h₂.exists_update
        obtain ⟨c', hc', rfl⟩ := h₁'.exists_update
        obtain ⟨d', hd', h⟩ := h₂'.exists_update
        exact hu _ _ _ _ (e₁ _ _ _ hc) (e₁ _ _ _ hc') (e₁ _ _ _ hd) (h ▸ e₁ _ _ _ hd')
    refine ⟨fun s => if s 0 = true then
      v (Fin.tail s) * (u (Fin.cons false (Fin.tail s)) s)⁻¹ else v (Fin.tail s), fun s t h => ?_⟩
    obtain ⟨c, hc, rfl⟩ := h.exists_update
    obtain ⟨b, s, rfl⟩ : ∃ b s', s = Fin.cons b s' := ⟨s 0, Fin.tail s, (Fin.cons_self_tail s).symm⟩
    refine Fin.cases (fun hc h => ?_) (fun d hd h => ?_) c hc h
    · obtain rfl : b = false := hc
      rw [Fin.update_cons_zero]
      simp
    · replace hd : s d = false := hd
      rw [← Fin.cons_update]
      have hv' := hv s _ (isCubeEdge_update hd)
      cases b
      · simpa using hv'
      · have hsq := hu _ _ _ _ (e₁ false s d hd) (e₀ _) (e₀ s) (e₁ true s d hd)
        simp only [Fin.cons_zero, Fin.tail_cons, if_true]
        rw [← hv', mul_assoc, mul_assoc]
        refine congrArg _ ?_
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq,
          mul_comm _ (u _ (Fin.cons true s)), ← hsq, mul_comm]

variable {C : Type*} [Category C] [Preadditive C] [Linear R C]

/-- **Sprinkling units**: isomorphisms at the vertices that carry the edges of one commutative cube
to unit multiples of those of another become, multiplied by units, an isomorphism of the cubes,
provided that no scalar but zero kills two edges in a row. -/
theorem exists_units_of_cubes {n : ℕ} {A B : (Fin n → Bool) → C} {f : ∀ s t, A s ⟶ A t}
    {g : ∀ s t, B s ⟶ B t}
    (hf : ∀ s s₁ t, IsCubeEdge s s₁ → IsCubeEdge s₁ t → f s s₁ ≫ f s₁ t = f s t)
    (hg : ∀ s s₁ t, IsCubeEdge s s₁ → IsCubeEdge s₁ t → g s s₁ ≫ g s₁ t = g s t)
    (hne : ∀ s s₁ t, IsCubeEdge s s₁ → IsCubeEdge s₁ t → ∀ c : R, c • g s t = 0 → c = 0)
    (i : ∀ s, A s ≅ B s) (u : (Fin n → Bool) → (Fin n → Bool) → Rˣ)
    (hu : ∀ s t, IsCubeEdge s t → f s t ≫ (i t).hom = (u s t : R) • ((i s).hom ≫ g s t)) :
    ∃ v : (Fin n → Bool) → Rˣ, ∀ s t, IsCubeEdge s t →
      f s t ≫ ((v t : R) • (i t).hom) = ((v s : R) • (i s).hom) ≫ g s t := by
  have h₂ : ∀ s s₁ t, IsCubeEdge s s₁ → IsCubeEdge s₁ t →
      f s t ≫ (i t).hom = ((u s s₁ * u s₁ t : Rˣ) : R) • ((i s).hom ≫ g s t) := by
    intro s s₁ t h h'
    rw [← hf s s₁ t h h', ← hg s s₁ t h h', Category.assoc, hu _ _ h', Linear.comp_smul,
      ← Category.assoc, hu _ _ h, Linear.smul_comp, smul_smul, Category.assoc, Units.val_mul,
      mul_comm]
  obtain ⟨v, hv⟩ := exists_vertexUnits u fun s s₁ s₂ t h₁ h₁' h₂' h₂'' => by
    refine Units.ext (sub_eq_zero.1 (hne s s₁ t h₁ h₁' _ ((cancel_epi (i s).hom).1 ?_)))
    rw [Linear.comp_smul, sub_smul, ← h₂ s s₁ t h₁ h₁', ← h₂ s s₂ t h₂' h₂'', sub_self,
      Limits.comp_zero]
  refine ⟨v, fun s t h => ?_⟩
  rw [Linear.comp_smul, Linear.smul_comp, hu s t h, smul_smul, ← hv s t h, Units.val_mul]

/-- Signs may be moved from the edges to the vertices. -/
theorem comm_iff_of_signs {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') (i : A ⟶ B) (j : A' ⟶ B')
    {σ l e : ℤ} (hl : l * l = 1) (he : e * e = 1) :
    (σ • f) ≫ j = i ≫ ((l : R) • g) ↔ f ≫ ((l * (σ * e)) • j) = (e • i) ≫ g := by
  rw [Int.cast_smul_eq_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  constructor
  · intro h
    rw [show l * (σ * e) = (l * e) * σ by ring, mul_smul, h, ← mul_smul,
      show l * e * l = l * l * e by ring, hl, one_mul]
  · intro h
    have h' := congrArg ((l * e) • ·) h
    simp only [← mul_smul] at h'
    rwa [show l * e * (l * (σ * e)) = (l * l) * (e * e) * σ by ring,
      show l * e * e = l * (e * e) by ring, hl, he, one_mul, one_mul, mul_one] at h'

/-- A unit multiple of an isomorphism. -/
def unitMultiple {A B : C} (u : Rˣ) (i : A ≅ B) : A ≅ B where
  hom := (u : R) • i.hom
  inv := ((u⁻¹ : Rˣ) : R) • i.inv
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Iso.hom_inv_id, Units.mul_inv, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Iso.inv_hom_id, Units.inv_mul, one_smul]

end Cubes

/-- The saddle between two states of the formal cube, oriented alternately. -/
abbrev formalSaddle (R : Type) [CommRing R] (ω : Rˣ) (X : OrientedTangleDiagram [])
    (s t : X.State) :
    (DisCob.of (DisorientedSmoothing.ofCircles (X.smoothing s).Loop) : DisCob R ω) ⟶
      DisCob.of (DisorientedSmoothing.ofCircles (X.smoothing t).Loop) :=
  (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map (Cob3l.homMk (X.cubeCob s t))

/-- The saddle between two states of the disoriented cube. -/
abbrev disorientedSaddle (R : Type) [CommRing R] (ω : Rˣ) (X : OrientedTangleDiagram [])
    (s t : X.State) : stateObject R ω X s ⟶ stateObject R ω X t :=
  DisCob.ofSurface (X.toCode.1.saddleSurface X.toCode.2 s t)

/-- The edge of the disoriented cube is its saddle with a sign. -/
theorem edgeMap_update (s : X.State) (c : X.Crossing) (hc : s c = false) :
    X.toCode.1.edgeMap X.toCode.2 R ω s (Function.update s c true) =
      ((-1 : R) ^ X.toCode.1.laterDisoriented X.toCode.2 s c) •
        disorientedSaddle R ω X s (Function.update s c true) := by
  refine (Finset.sum_eq_single c (fun d _ hd => if_neg fun h => hd ?_) fun h =>
    absurd (Finset.mem_univ c) h).trans (if_pos ⟨hc, rfl⟩)
  exact absurd (h.1.symm.trans ((Function.update_of_ne hd true s).symm.trans
    ((congrFun h.2 d).trans (Function.update_self d true s)))) Bool.false_ne_true

/-- The edge of the formal cube is its saddle with a sign. -/
theorem map_cubeEdge_of_isCubeEdge {s t : X.State} (h : IsCubeEdge s t) :
    (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map
        ((Cob3l.quotient 0).map (cubeEdge X.cubeFreeMap Fin.instLinearOrder s t)) =
      cubeSign Fin.instLinearOrder s t • formalSaddle R ω X s t := by
  have : (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).Additive := LinkHom.seamlessCob_additive R ω
  rw [cubeEdge_eq _ _ h, Functor.map_zsmul, Functor.map_zsmul]
  rfl

/-- Saddles compose in the formal cube. -/
theorem formalSaddle_comp {s s₁ t : X.State} (h : IsCubeEdge s s₁) (h' : IsCubeEdge s₁ t) :
    formalSaddle R ω X s s₁ ≫ formalSaddle R ω X s₁ t = formalSaddle R ω X s t := by
  refine (Functor.map_comp _ _ _).symm.trans (congrArg _ ?_)
  refine ((Cob3l.quotient 0).map_comp _ _).symm.trans (congrArg (Cob3l.quotient 0).map ?_)
  refine X.toTangleDiagram.freeMk_cubeCob_comp s s₁ t fun c => ?_
  by_cases hs : s c = true
  · exact .inl ((h.1 c hs).trans hs.symm)
  · by_cases hu : s₁ c = true
    · exact .inr (hu.trans (h'.1 c hu).symm)
    · exact .inl (((Bool.not_eq_true _).mp hu).trans ((Bool.not_eq_true _).mp hs).symm)

/-- Saddles compose in the disoriented cube. -/
theorem disorientedSaddle_comp {s s₁ t : X.State} (h : IsCubeEdge s s₁) (h' : IsCubeEdge s₁ t) :
    disorientedSaddle R ω X s s₁ ≫ disorientedSaddle R ω X s₁ t =
      disorientedSaddle R ω X s t := by
  obtain ⟨c, hc, rfl⟩ := h.exists_update
  obtain ⟨d, hd, rfl⟩ := h'.exists_update
  refine X.toCode.1.ofSurface_saddle_comp X.toCode.2 R ω s c d fun hcd => ?_
  subst hcd
  simp at hd

/-- **The two sign rules differ by signs of the states**: isomorphisms at the states carry the
signed edge from `s` to `t` if and only if, multiplied by the signs of their states, they carry
the saddle. -/
theorem comm_iff_saddle (i : ∀ s : X.State,
      (DisCob.of (DisorientedSmoothing.ofCircles (X.smoothing s).Loop) : DisCob R ω) ≅
        stateObject R ω X s) {s t : X.State} (h : IsCubeEdge s t) :
    (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map
          ((Cob3l.quotient 0).map (cubeEdge X.cubeFreeMap Fin.instLinearOrder s t)) ≫ (i t).hom =
        (i s).hom ≫ X.toCode.1.edgeMap X.toCode.2 R ω s t ↔
      formalSaddle R ω X s t ≫ ((X.toCode.1.orderSign X.toCode.2 t : ℤ) • (i t).hom) =
        ((X.toCode.1.orderSign X.toCode.2 s : ℤ) • (i s).hom) ≫ disorientedSaddle R ω X s t := by
  have h₁ := map_cubeEdge_of_isCubeEdge (R := R) (ω := ω) h
  obtain ⟨c, hc, rfl⟩ := h.exists_update
  have h₂ := edgeMap_update (R := R) (ω := ω) s c hc
  have h₃ := X.toCode.1.orderSign_update X.toCode.2 s c hc
  have hl : ((-1 : R) ^ X.toCode.1.laterDisoriented X.toCode.2 s c) =
    (((-1 : ℤ) ^ X.toCode.1.laterDisoriented X.toCode.2 s c : ℤ) : R) := by push_cast; rfl
  rw [hl] at h₂
  refine (iff_of_eq (congrArg₂ (fun p q => p ≫ (i _).hom = (i s).hom ≫ q) h₁ h₂)).trans ?_
  refine (comm_iff_of_signs _ _ _ _ ?_ (Int.units_coe_mul_self _)).trans
    (iff_of_eq (congrArg (fun n : ℤ => _ ≫ (n • _) = _) h₃.symm))
  rw [← mul_pow]; simp

/-- **Comparisons up to units**: isomorphisms of degree zero at the states that carry each saddle to
a unit multiple of the saddle become, multiplied by units, a comparison, provided that no scalar
but zero kills two saddles in a row. -/
theorem exists_comparison_of_units (i : ∀ s : X.State,
      (DisCob.of (DisorientedSmoothing.ofCircles (X.smoothing s).Loop) : DisCob R ω) ≅
        stateObject R ω X s)
    (h₀ : ∀ s, (i s).hom ∈ DisCob.ofDegree R ω 0 _ _ ∧ (i s).inv ∈ DisCob.ofDegree R ω 0 _ _)
    (hu : ∀ s t, IsCubeEdge s t → ∃ u : Rˣ, formalSaddle R ω X s t ≫ (i t).hom =
      (u : R) • ((i s).hom ≫ disorientedSaddle R ω X s t))
    (hne : ∀ s s₁ t, IsCubeEdge s s₁ → IsCubeEdge s₁ t →
      ∀ c : R, c • disorientedSaddle R ω X s t = 0 → c = 0) :
    ∃ (κ : FormalComparison R ω X) (v : X.State → Rˣ),
      ∀ s, (κ.iso s).hom = (v s : R) • (i s).hom := by
  classical
  choose u hu using hu
  obtain ⟨v, hv⟩ := exists_units_of_cubes (fun _ _ _ => formalSaddle_comp)
    (fun _ _ _ => disorientedSaddle_comp) hne i
    (fun s t => if h : IsCubeEdge s t then u s t h else 1) fun s t h => by
      rw [dif_pos h]; exact hu s t h
  let w : X.State → Rˣ := fun s => Units.map (Int.castRingHom R).toMonoidHom
    (X.toCode.1.orderSign X.toCode.2 s)
  refine ⟨⟨fun s => unitMultiple (w s * v s) (i s), fun s => Submodule.smul_mem _ _ (h₀ s).1,
    fun s => Submodule.smul_mem _ _ (h₀ s).2, fun s t h => ?_⟩, fun s => w s * v s, fun s => rfl⟩
  have hw : ∀ s, (X.toCode.1.orderSign X.toCode.2 s : ℤ) • (unitMultiple (w s * v s) (i s)).hom =
      (v s : R) • (i s).hom := fun s => by
    rw [← Int.cast_smul_eq_zsmul R]
    refine (smul_smul _ _ _).trans (congrArg (· • _) ?_)
    rw [Units.val_mul, ← mul_assoc]
    refine (congrArg (· * _) ?_).trans (one_mul _)
    exact (Int.cast_mul _ _).symm.trans ((congrArg _ (Int.units_coe_mul_self _)).trans Int.cast_one)
  refine (comm_iff_saddle (fun s => unitMultiple (w s * v s) (i s)) h).2 ?_
  exact (congrArg (_ ≫ ·) (hw t)).trans ((hv s t h).trans (congrArg (· ≫ _) (hw s)).symm)

end Export
