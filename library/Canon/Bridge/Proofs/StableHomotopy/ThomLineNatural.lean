import Canon.Bridge.Proofs.StableHomotopy.ThomLineHomotopy
import Canon.Bridge.Proofs.StableHomotopy.ThomModelNatural

/-!
# The homotopy of the line is natural

At every stage the homotopy between the two models of the line of the last vector commutes with
the structure maps, reverses its time under a map of points that reverses the sign, and commutes
with stabilisation.

## Main statements

* `StiefelThom.Comparison.lineClass_structFun`, `StiefelThom.Comparison.lineClass_map`,
  `StiefelThom.Comparison.lineClass_stab`.
-/

noncomputable section

open CategoryTheory OnePoint Matrix
open scoped unitInterval

open Canon.StableHomotopy (Ambient Frame ThomDatum UniversalSpace ballClass gain frameProj
  pushVector raiseBall)

namespace StiefelThom.Comparison

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {N n q : ℕ}
  {Γ Γ' P P' : Type} [Group Γ] [Group Γ'] [TopologicalSpace P] [TopologicalSpace P']
  [MulAction Γ P] [MulAction Γ' P'] {ρ : Γ →* orthogonalGroup (Fin N) ℝ}
  {ρ' : Γ' →* orthogonalGroup (Fin n) ℝ} {D : ThomDatum ι} {D' : ThomDatum ι'}
  (C : Comparison ρ P D) (C' : Comparison ρ' P' D') (X : D.Contraction D')
  (h : N = n + 1) {φ : Γ →* Γ'} {ε : Γ →* ℤˣ} (hρ : IsSplitBlock h ρ ρ' φ ε) (f : C(P, P'))
  (hf : ∀ γ p, f (γ • p) = φ γ • f p) (hsgn : ∀ γ p, C.sgn (γ • p) = ε γ * C.sgn p)
  (hcoord : ∀ i, C.e (X.coord i) = Fin.castLE (by omega) (C'.e i))
  (hspecial : C.e X.special = ⟨n, by omega⟩)
  (hshift : ∀ p, C'.shift (C'.sgn p) = 1)

/-- Reading the coordinates one level up commutes with a new height. -/
theorem elim_cons_lineIndex (z : ℝ) (w : Ambient ι q) (k : ι' ⊕ Fin (q + 1 + 1)) :
    (Sum.elim (fun i => w (Sum.inl i)) (Fin.cons z fun a => w (Sum.inr a)) : Ambient ι (q + 1))
        (lineIndex X (q + 1) k) =
      (Sum.elim (fun i => w (lineIndex X q (Sum.inl i)))
        (Fin.cons z fun a => w (lineIndex X q (Sum.inr a))) : Ambient ι' (q + 1 + 1)) k := by
  rcases k with i | a
  · rfl
  · induction a using Fin.cases with
    | zero => simp [lineIndex, Canon.StableHomotopy.ThomDatum.Contraction.ambientFun]
    | succ b =>
      induction b using Fin.lastCases with
      | last => simp [lineIndex, Canon.StableHomotopy.ThomDatum.Contraction.ambientFun]
      | cast b =>
        simp only [lineIndex, Canon.StableHomotopy.ThomDatum.Contraction.ambientFun, Sum.map_inr,
          Sum.elim_inr, Fin.cons_succ, Fin.val_cast, Fin.val_succ, Fin.val_castSucc,
          add_lt_add_iff_right, b.2, dif_pos]
        exact Fin.cons_succ (α := fun _ => ℝ) z (fun a => w (Sum.inr a)) b

/-- The homotopy commutes with the structure maps. -/
theorem linePoint_raise (τ u t : I) (x : Disc P true q N N) :
    C.linePoint C' X h f hcoord hspecial τ (Disc.raise u x) t =
      D'.suspendPoint (u, C.linePoint C' X h f hcoord hspecial τ x t) := by
  have hy : C.lineDisc h f (Disc.raise u x) t = Disc.raise u (C.lineDisc h f x t) :=
    Disc.splitLine_raise h f C.sgn t u x
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · show reindexFrame C'.e (C.lineDisc h f (Disc.raise u x) t) = _
    rw [hy]
    exact C'.reindexFrame_raise u _
  · show ballClass (reindex C'.e (C.lineDisc h f (Disc.raise u x) t).1.2.2)
      (C.lineField C' X h f τ (Disc.raise u x) t) = _
    rw [hy, C'.reindex_raise]
    refine Canon.StableHomotopy.ballClass_raise u _ _ fun hr _ => ?_
    rw [lineField, hy, C'.reindexFrame_raise, C'.reindex_raise,
      Canon.StableHomotopy.gain_raiseBall hr, Canon.StableHomotopy.frameProj_raise]
    have hfield : C.lineVectorField X (Disc.raise u x) t =
        Sum.elim (fun i => C.lineVectorField X x t (Sum.inl i))
          (Fin.cons ((2 * (u : ℝ) - 1) / (1 - |2 * (u : ℝ) - 1|))
            fun a => C.lineVectorField X x t (Sum.inr a)) := by
      rw [lineVectorField, C.reindexFrame_raise, C.reindex_raise,
        Canon.StableHomotopy.gain_raiseBall hr, Canon.StableHomotopy.frameProj_raise]
      funext k
      rcases k with i | a
      · rfl
      · induction a using Fin.cases with
        | zero => simp [Canon.StableHomotopy.Frame.raise]
        | succ b =>
          simp [Canon.StableHomotopy.Frame.raise, lineVectorField, signedHeight, Disc.raise]
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfield, elim_cons_lineIndex]
    rcases k with i | a
    · simp [lineField]
    · induction a using Fin.cases with
      | zero => simp only [Sum.elim_inr, Fin.cons_zero]; ring
      | succ b => simp [lineField]

theorem lineClass_mk (x : Disc P true q N N) (τ t : I) :
    C.lineClass C' X h hρ f hf hsgn hcoord hspecial hshift (Space.mk ρ x, (τ, t)) =
      Quotient.mk (D'.thomSetoid (q + 1)) (C.linePoint C' X h f hcoord hspecial τ x t) :=
  rfl

/-- The classes commute with the structure maps. -/
theorem lineClass_structFun (τ u t : I) (z : Space ρ P true N q) :
    C.lineClass C' X h hρ f hf hsgn hcoord hspecial hshift (Space.structFun ρ (u, z), (τ, t)) =
      D'.suspendClass
        (u, C.lineClass C' X h hρ f hf hsgn hcoord hspecial hshift (z, (τ, t))) := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | v
    · exact congrArg (Quotient.mk _) (C.linePoint_raise C' X h f hcoord hspecial τ u t x)
    · exact Quotient.sound (Or.inl ⟨rfl, D'.suspendPoint_infty (Or.inr (Or.inr rfl))⟩)

/-- A map of points that reverses the sign reverses the time. -/
theorem linePoint_map {g : P → P} (hfg : ∀ p, f (g p) = f p) (hs : ∀ p, C.sgn (g p) = -C.sgn p)
    (τ t : I) (x : Disc P true q N N) :
    C.linePoint C' X h f hcoord hspecial τ (Disc.map g x) t =
      C.linePoint C' X h f hcoord hspecial τ x (unitInterval.symm t) := by
  have hy : C.lineDisc h f (Disc.map g x) t = C.lineDisc h f x (unitInterval.symm t) :=
    Disc.splitLine_map h f C.sgn hfg hs t x
  have habs : |2 * ((unitInterval.symm t : I) : ℝ) - 1| = |2 * (t : ℝ) - 1| := by
    rw [unitInterval.coe_symm_eq, ← abs_neg]
    ring_nf
  have hfield : C.lineVectorField X (Disc.map g x) t =
      C.lineVectorField X x (unitInterval.symm t) := by
    show frameProj (reindexFrame C.e x) (gain (reindex C.e x.1.2.2)) +
      (C.signedHeight (Disc.map g x) t / (1 - |2 * (t : ℝ) - 1|)) •
        (reindexFrame C.e x).1 X.special = _
    rw [lineVectorField, habs]
    refine congrArg (fun r : ℝ => _ + (r / _) • _) ?_
    show ((C.sgn (g x.1.1) : ℤ) : ℝ) * _ = ((C.sgn x.1.1 : ℤ) : ℝ) * _
    rw [hs, unitInterval.coe_symm_eq, Units.val_neg, Int.cast_neg]
    ring
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact congrArg C'.toSpace (hfg _)
  · show reindexFrame C'.e (C.lineDisc h f (Disc.map g x) t) = _
    rw [hy]
    rfl
  · show ballClass _ (C.lineField C' X h f τ (Disc.map g x) t) = _
    rw [lineField, hfield, hy]
    rfl

/-- The classes reverse the time under a map of points that reverses the sign. -/
theorem lineClass_map {g : P → P} (hg : ∀ (γ : Γ) p, g (γ • p) = γ • g p)
    (hfg : ∀ p, f (g p) = f p) (hs : ∀ p, C.sgn (g p) = -C.sgn p) (τ t : I)
    (z : Space ρ P true N q) :
    C.lineClass C' X h hρ f hf hsgn hcoord hspecial hshift
        (Space.map (φ := MonoidHom.id Γ) (fun _ => rfl) hg z, (τ, t)) =
      C.lineClass C' X h hρ f hf hsgn hcoord hspecial hshift (z, (τ, unitInterval.symm t)) := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | v
    · show C.lineClass C' X h hρ f hf hsgn hcoord hspecial hshift
          (Space.mk ρ (Disc.map g x), (τ, t)) =
        C.lineClass C' X h hρ f hf hsgn hcoord hspecial hshift
          (Space.mk ρ x, (τ, unitInterval.symm t))
      rw [lineClass_mk, lineClass_mk, C.linePoint_map C' X h f hcoord hspecial hfg hs τ t x]
    · show C.lineClass C' X h hρ f hf hsgn hcoord hspecial hshift (Space.base ρ, (τ, t)) =
        C.lineClass C' X h hρ f hf hsgn hcoord hspecial hshift
          (Space.base ρ, (τ, unitInterval.symm t))
      exact (C.lineClass_eq_base C' X h hρ f hf hsgn hcoord hspecial hshift (Space.base ρ) τ t
        (Or.inl rfl)).trans (C.lineClass_eq_base C' X h hρ f hf hsgn hcoord hspecial hshift
          (Space.base ρ) τ (unitInterval.symm t) (Or.inl rfl)).symm

section Stab

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
  {Γ₁ Γ₁' P₁ P₁' : Type}
  [Group Γ₁] [Group Γ₁'] [TopologicalSpace P₁] [TopologicalSpace P₁'] [MulAction Γ₁ P₁]
  [MulAction Γ₁' P₁'] {ρ₁ : Γ₁ →* orthogonalGroup (Fin (N + 1)) ℝ}
  {ρ₁' : Γ₁' →* orthogonalGroup (Fin (n + 1)) ℝ} {E : ThomDatum κ} {E' : ThomDatum κ'}
  (C₁ : Comparison ρ₁ P₁ E) (C₁' : Comparison ρ₁' P₁' E') (X₁ : E.Contraction E')
  (h₁ : N + 1 = n + 1 + 1) {φ₁ : Γ₁ →* Γ₁'} {ε₁ : Γ₁ →* ℤˣ}
  (hρ₁ : IsSplitBlock h₁ ρ₁ ρ₁' φ₁ ε₁) (f₁ : C(P₁, P₁'))
  (hf₁ : ∀ γ p, f₁ (γ • p) = φ₁ γ • f₁ p) (hsgn₁ : ∀ γ p, C₁.sgn (γ • p) = ε₁ γ * C₁.sgn p)
  (hcoord₁ : ∀ i, C₁.e (X₁.coord i) = Fin.castLE (by omega) (C₁'.e i))
  (hspecial₁ : C₁.e X₁.special = ⟨n + 1, by omega⟩)
  (hshift₁ : ∀ p, C₁'.shift (C₁'.sgn p) = 1)
  {F : D.Map E} {G : D'.Map E'} {g : P → P₁} {g' : P' → P₁'}
  (he : ∀ i, C₁.e (F.coord i) = (C.e i).succ) (he' : ∀ i, C₁'.e (G.coord i) = (C'.e i).succ)
  (hsp : F.coord X.special = X₁.special)
  (hco : ∀ i, F.coord (X.coord i) = X₁.coord (G.coord i))
  (hfg : ∀ p, f₁ (g p) = g' (f p)) (hgs : ∀ p, C₁.sgn (g p) = C.sgn p)
  (hspace : ∀ p, C₁'.toSpace (g' p) = UniversalSpace.map G.hom (C'.toSpace p))

include hsp hco in
/-- Reading the coordinates one level up commutes with new coordinates. -/
theorem pushVector_lineIndex (w : Ambient ι q) (k : κ' ⊕ Fin (q + 1)) :
    pushVector F.coord w (lineIndex X₁ q k) =
      pushVector G.coord (fun l => w (lineIndex X q l)) k := by
  rcases k with i | j
  · by_cases hi : ∃ l, G.coord l = i
    · obtain ⟨l, rfl⟩ := hi
      simp only [lineIndex, Canon.StableHomotopy.ThomDatum.Contraction.ambientFun, Sum.map_inl,
        Sum.elim_inl, id_eq, ← hco]
      simp [pushVector, F.coord.injective.extend_apply, G.coord.injective.extend_apply]
    · have h' : ¬∃ a, F.coord a = X₁.coord i := fun ⟨a, ha⟩ => by
        obtain ⟨l, rfl⟩ := X.exists_coord a fun e => X₁.coord_ne i (by rw [← ha, e, hsp])
        exact hi ⟨l, X₁.coord.injective ((hco l).symm.trans ha)⟩
      simp [pushVector, lineIndex, Canon.StableHomotopy.ThomDatum.Contraction.ambientFun,
        Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ h']
  · by_cases hj : (j : ℕ) < q
    · simp [pushVector, lineIndex, Canon.StableHomotopy.ThomDatum.Contraction.ambientFun, hj]
    · simp [pushVector, lineIndex, Canon.StableHomotopy.ThomDatum.Contraction.ambientFun, hj,
        ← hsp, F.coord.injective.extend_apply]

include he he' hsp hco hfg hgs hspace in
/-- The homotopy commutes with stabilisation. -/
theorem linePoint_stab (τ t : I) (x : Disc P true q N N) :
    C₁.linePoint C₁' X₁ h₁ f₁ hcoord₁ hspecial₁ τ (Disc.stab g x) t =
      G.point (C.linePoint C' X h f hcoord hspecial τ x t) := by
  have hout : ∀ {M : ℕ} (b : Fin (M + 1)), b ∉ Set.range Fin.succ → b = 0 := fun b hb =>
    by_contra fun h => hb ⟨b.pred h, Fin.succ_pred b h⟩
  have hfr : ∀ {M r : ℕ} {Q Q' : Type} {κ₀ ι₀ : Type} [Fintype κ₀] [DecidableEq κ₀] [Fintype ι₀]
      [DecidableEq ι₀] {e₀ : ι₀ ≃ Fin M} {e₁ : κ₀ ≃ Fin (M + 1)} {c : ι₀ ↪ κ₀} (k : Q → Q'),
      (∀ i, e₁ (c i) = (e₀ i).succ) → ∀ y : Disc Q true r M M,
        reindexFrame e₁ (Disc.stab k y) = Frame.complete c (reindexFrame e₀ y) ∧
          reindex e₁ (Disc.stab k y).1.2.2 = pushVector c (reindex e₀ y.1.2.2) := by
    intro M r Q Q' κ₀ ι₀ _ _ _ _ e₀ e₁ c k hek y
    refine ⟨reindexFrame_complete hek (fun j a => consFrame_inl_succ _ a j)
      (fun j i => consFrame_inr_succ_succ _ i j) (fun j b hb => ?_) (fun b hb => ?_),
      reindex_push hek (fun a => rfl) (fun j => cons_inr_succ y.1.2.2 0 j) fun b hb => ?_⟩
    · obtain rfl := hout b hb
      exact consFrame_inr_zero_succ _ j
    · obtain rfl := hout b hb
      funext l
      rcases l with a | j
      · simp [Disc.stab]
      · induction j using Fin.cases <;> simp [Disc.stab]
    · obtain rfl := hout b hb
      exact cons_inr_zero y.1.2.2 0
  obtain ⟨hF, hW⟩ := hfr g he x
  obtain ⟨hF', hW'⟩ := hfr g' he' (C.lineDisc h f x t)
  have hy : C₁.lineDisc h₁ f₁ (Disc.stab g x) t = Disc.stab g' (C.lineDisc h f x t) :=
    Disc.splitLine_stab h h₁ hfg hgs t x
  have hspv : (Frame.complete F.coord (reindexFrame C.e x)).1 X₁.special =
      pushVector F.coord ((reindexFrame C.e x).1 X.special) := by
    rw [← hsp]
    simp [Canon.StableHomotopy.Frame.complete, F.coord.injective.extend_apply]
  have hfield : C₁.lineVectorField X₁ (Disc.stab g x) t =
      pushVector F.coord (C.lineVectorField X x t) := by
    rw [lineVectorField, lineVectorField, hF, hW, Canon.StableHomotopy.gain_pushVector,
      Canon.StableHomotopy.frameProj_complete, hspv, Canon.StableHomotopy.pushVector_add,
      Canon.StableHomotopy.pushVector_smul]
    refine congrArg (fun r : ℝ => _ + (r / _) • _) ?_
    show ((C₁.sgn (g x.1.1) : ℤ) : ℝ) * _ = _
    rw [hgs]
    rfl
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · show C₁'.toSpace (f₁ (g x.1.1)) = UniversalSpace.map G.hom (C'.toSpace (f x.1.1))
    rw [hfg, hspace]
  · show reindexFrame C₁'.e (C₁.lineDisc h₁ f₁ (Disc.stab g x) t) = _
    rw [hy]
    exact hF'
  · show ballClass (reindex C₁'.e (C₁.lineDisc h₁ f₁ (Disc.stab g x) t).1.2.2)
        (C₁.lineField C₁' X₁ h₁ f₁ τ (Disc.stab g x) t) =
      OnePoint.map (pushVector G.coord)
        (ballClass (reindex C'.e (C.lineDisc h f x t).1.2.2) (C.lineField C' X h f τ x t))
    have hlf : C₁.lineField C₁' X₁ h₁ f₁ τ (Disc.stab g x) t =
        pushVector G.coord (C.lineField C' X h f τ x t) := by
      rw [lineField, lineField, hfield, hy, hF', hW', Canon.StableHomotopy.gain_pushVector,
        Canon.StableHomotopy.frameProj_complete, Canon.StableHomotopy.pushVector_add,
        Canon.StableHomotopy.pushVector_smul, Canon.StableHomotopy.pushVector_smul]
      exact congrArg (fun v => (1 - (τ : ℝ)) • v + _)
        (funext fun k => pushVector_lineIndex X X₁ hsp hco _ k)
    rw [hy, hW', hlf]
    by_cases hlt : reindex C'.e (C.lineDisc h f x t).1.2.2 ⬝ᵥ
        reindex C'.e (C.lineDisc h f x t).1.2.2 < 1
    · rw [Canon.StableHomotopy.ballClass_of_lt hlt, Canon.StableHomotopy.ballClass_of_lt
        (by rwa [Canon.StableHomotopy.pushVector_dotProduct]), OnePoint.map_some]
    · rw [Canon.StableHomotopy.ballClass_of_not_lt hlt, Canon.StableHomotopy.ballClass_of_not_lt
        (by rwa [Canon.StableHomotopy.pushVector_dotProduct]), OnePoint.map_infty]

variable {ι₀ : Γ →* Γ₁} (hι : ∀ γ, (ρ₁ (ι₀ γ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) =
    succDiag (ρ γ)) (hgι : ∀ γ p, g (γ • p) = ι₀ γ • g p)

include he he' hsp hco hfg hgs hspace in
/-- The classes commute with stabilisation. -/
theorem lineClass_stab (τ t : I) (z : Space ρ P true N q) :
    C₁.lineClass C₁' X₁ h₁ hρ₁ f₁ hf₁ hsgn₁ hcoord₁ hspecial₁ hshift₁
        (Space.stab hι hgι z, (τ, t)) =
      G.pointClass (C.lineClass C' X h hρ f hf hsgn hcoord hspecial hshift (z, (τ, t))) := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | v
    · exact congrArg (Quotient.mk _) (C.linePoint_stab C' X h f hcoord hspecial C₁ C₁' X₁ h₁ f₁
        hcoord₁ hspecial₁ he he' hsp hco hfg hgs hspace τ t x)
    · exact (G.spectrumMap.map_base (q + 1)).symm

end Stab

end StiefelThom.Comparison
