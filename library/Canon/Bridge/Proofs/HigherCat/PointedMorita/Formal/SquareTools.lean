import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Companion

/-!
# Tools for pasting squares

Identity arrows without naming their ends, restrictions to repeated vertices, covers given by
their vertices, and the composites of split and invertible arrows.

## Main definitions and results

* `HigherCat.PointedMorita.SquareData.IsOne`: identity arrows.
* `HigherCat.PointedMorita.SquareCalculus.exists_iso_of_edges`: two triangles with the same edges
  are isomorphic by an isomorphism with identity edges.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

/-- Postcomposition of an empty list of vertices. -/
theorem comp_vecEmpty {α β : Type*} (f : α → β) : f ∘ (![] : Fin 0 → α) = ![] :=
  funext fun i => i.elim0

/-- Postcomposition of a list of vertices. -/
theorem comp_vecCons {α β : Type*} {n : ℕ} (f : α → β) (a : α) (g : Fin n → α) :
    f ∘ Matrix.vecCons a g = Matrix.vecCons (f a) (f ∘ g) :=
  funext fun i => Fin.cases rfl (fun _ => rfl) i

namespace SquareData

variable (C : SquareData.{u}) {m n : ℕ}

/-- The arrow is the identity of its source. -/
def IsOne (f : C.Mor n) : Prop :=
  f = C.one (C.src f)

variable {C}

/-- An identity is one. -/
theorem isOne_one (x : C.Ob n) : C.IsOne (C.one x) := by
  rw [IsOne, C.src_one]

/-- An arrow equal to some identity is one. -/
theorem IsOne.of_eq {f : C.Mor n} {x : C.Ob n} (h : f = C.one x) : C.IsOne f :=
  h ▸ isOne_one x

/-- An identity is the identity of its target. -/
theorem IsOne.eq_one_tgt {f : C.Mor n} (h : C.IsOne f) : f = C.one (C.tgt f) :=
  h.trans (congrArg C.one (by rw [h, C.tgt_one, C.src_one]))

/-- Identities with one target are equal. -/
theorem IsOne.eq {f g : C.Mor n} (hf : C.IsOne f) (hg : C.IsOne g) (h : C.tgt f = C.tgt g) :
    f = g :=
  hf.eq_one_tgt.trans ((congrArg C.one h).trans hg.eq_one_tgt.symm)

/-- An identity is invertible. -/
theorem IsOne.isIso {f : C.Mor n} (h : C.IsOne f) : C.IsIso f := by
  rw [h]
  exact C.isIso_one _

/-- Restrictions of identities are identities. -/
theorem IsOne.resM (θ : ⦋m⦌ ⟶ ⦋n⦌) {f : C.Mor n} (h : C.IsOne f) : C.IsOne (C.resM θ f) :=
  .of_eq ((congrArg (C.resM θ) h).trans (C.resM_one θ _))

/-- Tensor products of identities are identities. -/
theorem IsOne.tenM {f g : C.Mor n} (hf : C.IsOne f) (hg : C.IsOne g) : C.IsOne (C.tenM f g) :=
  .of_eq ((congrArg₂ C.tenM hf hg).trans (C.tenM_one _ _))

/-- An identity before an arrow can be left out. -/
theorem IsOne.comp_left {f g : C.Mor n} (hf : C.IsOne f) (h : C.tgt f = C.src g) :
    C.comp f g h = g :=
  (C.comp_congr hf rfl h).trans (C.one_comp' _)

/-- An identity after an arrow can be left out. -/
theorem IsOne.comp_right {f g : C.Mor n} (hg : C.IsOne g) (h : C.tgt f = C.src g) :
    C.comp f g h = f :=
  (C.comp_congr rfl hg h).trans (C.comp_one' _)

variable (C)

/-- The degenerate arrow of an identity. -/
theorem degM_one (x : C.Ob 0) : C.degM n (C.one x) = C.one (C.deg n x) :=
  C.resM_one _ x

/-- The degenerate arrow of a tensor product. -/
theorem degM_tenM (f g : C.Mor 0) : C.degM n (C.tenM f g) = C.tenM (C.degM n f) (C.degM n g) :=
  C.resM_tenM _ f g

/-- A restriction to one repeated vertex is degenerate. -/
theorem res_eq_deg (θ : ⦋m⦌ ⟶ ⦋n⦌) (v : ⦋0⦌ ⟶ ⦋n⦌)
    (h : SimplexCategory.const ⦋m⦌ ⦋0⦌ 0 ≫ v = θ) (x : C.Ob n) :
    C.res θ x = C.deg m (C.res v x) := by
  rw [deg, C.res_res, h]

/-- A restriction to one repeated vertex is degenerate, on arrows. -/
theorem resM_eq_degM (θ : ⦋m⦌ ⟶ ⦋n⦌) (v : ⦋0⦌ ⟶ ⦋n⦌)
    (h : SimplexCategory.const ⦋m⦌ ⦋0⦌ 0 ≫ v = θ) (f : C.Mor n) :
    C.resM θ f = C.degM m (C.resM v f) := by
  rw [degM, C.resM_resM, h]

/-- The restriction along the identity operator. -/
theorem resM_vtx_id (f : C.Mor 1) : C.resM (vtx ![0, 1]) f = f := by
  rw [show vtx (m := 1) (n := 1) ![0, 1] = 𝟙 _ by decide, C.resM_id]

/-- The restriction along the identity operator, on chains. -/
theorem res_vtx_id (x : C.Ob 1) : C.res (vtx ![0, 1]) x = x := by
  rw [show vtx (m := 1) (n := 1) ![0, 1] = 𝟙 _ by decide, C.res_id]

/-- Equal restrictions of equal operators. -/
theorem res_congr {θ φ : ⦋m⦌ ⟶ ⦋n⦌} (h : θ = φ) (x : C.Ob n) : C.res θ x = C.res φ x :=
  h ▸ rfl

/-- Equal restrictions of equal operators, on arrows. -/
theorem resM_congr {θ φ : ⦋m⦌ ⟶ ⦋n⦌} (h : θ = φ) (f : C.Mor n) : C.resM θ f = C.resM φ f :=
  h ▸ rfl

/-- A restriction of a restriction, with the composite operator given. -/
theorem res_res_eq {l : ℕ} (ψ : ⦋l⦌ ⟶ ⦋m⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) {φ : ⦋l⦌ ⟶ ⦋n⦌} (h : ψ ≫ θ = φ)
    (x : C.Ob n) : C.res ψ (C.res θ x) = C.res φ x :=
  h ▸ C.res_res ψ θ x

/-- A restriction of a restriction, with the composite operator given, on arrows. -/
theorem resM_resM_eq {l : ℕ} (ψ : ⦋l⦌ ⟶ ⦋m⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) {φ : ⦋l⦌ ⟶ ⦋n⦌} (h : ψ ≫ θ = φ)
    (f : C.Mor n) : C.resM ψ (C.resM θ f) = C.resM φ f :=
  h ▸ C.resM_resM ψ θ f

variable {C}

/-- A split arrow followed by an invertible one is split. -/
theorem IsSplitEpi.comp_isIso {f g : C.Mor n} (hf : C.IsSplitEpi f) (hg : C.IsIso g)
    (h : C.tgt f = C.src g) : C.IsSplitEpi (C.comp f g h) := by
  obtain ⟨s, hs, e⟩ := hf
  obtain ⟨g', h₁, h₂, -, e'⟩ := hg
  have k : C.tgt g' = C.src s := by
    have e₀ := congrArg C.src e
    rw [C.src_comp, C.src_one] at e₀
    rw [h₂, ← h, e₀]
  have k' : C.tgt (C.comp g' s k) = C.src (C.comp f g h) := by rw [C.tgt_comp, C.src_comp, hs]
  refine ⟨_, k', ?_⟩
  rw [C.assoc g' s _ k (hs.trans (C.src_comp f g h).symm), C.tgt_comp, ← e']
  refine C.comp_congr rfl ?_ _
  rw [← C.assoc s f g hs h, C.comp_congr e rfl]
  exact C.one_comp' _

/-- The first of two arrows is split when the composite is and the second is invertible. -/
theorem IsSplitEpi.of_comp_isIso {f g : C.Mor n} {h : C.tgt f = C.src g}
    (hfg : C.IsSplitEpi (C.comp f g h)) (hg : C.IsIso g) : C.IsSplitEpi f := by
  obtain ⟨g', h₁, h₂, e, e'⟩ := hg
  have k : C.tgt (C.comp f g h) = C.src g' := (C.tgt_comp f g h).trans h₁
  have key : C.comp (C.comp f g h) g' k = f := by
    rw [C.assoc f g g' h h₁]
    exact (C.comp_congr rfl e _).trans (C.comp_one' _)
  exact key ▸ hfg.comp_isIso ⟨g, h₂, h₁, by rw [e', h₁], by rw [e, h₂]⟩ k

/-- The second of two arrows is split when the composite is. -/
theorem IsSplitEpi.of_comp {f g : C.Mor n} {h : C.tgt f = C.src g}
    (hfg : C.IsSplitEpi (C.comp f g h)) : C.IsSplitEpi g := by
  obtain ⟨s, hs, e⟩ := hfg
  have k : C.tgt s = C.src f := hs.trans (C.src_comp f g h)
  refine ⟨C.comp s f k, (C.tgt_comp s f k).trans h, ?_⟩
  rw [C.assoc s f g k h, e, C.tgt_comp]

/-- An invertible arrow is split. -/
theorem IsIso.isSplitEpi {f : C.Mor n} (hf : C.IsIso f) : C.IsSplitEpi f := by
  obtain ⟨g, -, h, -, e⟩ := hf
  exact ⟨g, h, e⟩

end SquareData

/-- Two overlapping intervals, given by their vertices. -/
theorem isCover_interval' {a b c n : ℕ} (p q r : ℕ) (ha : p + q = a) (hb : q + r = b) (hc : q = c)
    (hn : p + q + r = n) {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌} {δ : ⦋c⦌ ⟶ ⦋b⦌}
    (hθ : ∀ i, (θ.toOrderHom i : ℕ) = i) (hφ : ∀ i, (φ.toOrderHom i : ℕ) = i + p)
    (hγ : ∀ i, (γ.toOrderHom i : ℕ) = i + p) (hδ : ∀ i, (δ.toOrderHom i : ℕ) = i) :
    IsCover θ φ γ δ := by
  subst ha hb hc hn
  have h := IsCover.interval p q r
  convert h using 1 <;> refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
    Fin.ext ?_))
  · exact hθ i
  · exact hφ i
  · exact hγ i
  · exact hδ i

namespace SquareCalculus

open SquareData

variable {C : SquareCalculus.{u}}

/-- Triangles with the same edges are isomorphic by an arrow with identity edges. -/
theorem exists_iso_of_edges (C : SquareCalculus.{u}) {x y : C.Ob 2}
    (h₁ : C.res (vtx ![0, 1]) x = C.res (vtx ![0, 1]) y)
    (h₂ : C.res (vtx ![1, 2]) x = C.res (vtx ![1, 2]) y) :
    ∃ w : C.Mor 2, C.src w = x ∧ C.tgt w = y ∧ C.IsIso w ∧
      C.resM (vtx ![0, 1]) w = C.one (C.res (vtx ![0, 1]) x) ∧
      C.resM (vtx ![1, 2]) w = C.one (C.res (vtx ![1, 2]) x) := by
  obtain ⟨w, ws, wt, w₁, w₂⟩ := C.exists_lift isCover_two x y (C.one (C.res (vtx ![0, 1]) x))
    (C.one (C.res (vtx ![1, 2]) x)) (C.src_one _) (by rw [C.tgt_one, h₁]) (C.src_one _)
    (by rw [C.tgt_one, h₂]) (by
      rw [C.resM_one, C.resM_one, C.res_res, C.res_res]
      exact congrArg C.one (C.res_congr (by decide) x))
  exact ⟨w, ws, wt, C.isIso_of_cover isCover_two w (w₁ ▸ C.isIso_one _) (w₂ ▸ C.isIso_one _), w₁,
    w₂⟩

end SquareCalculus

end HigherCat.PointedMorita
