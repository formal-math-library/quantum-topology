import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.SquareCalculus

/-!
# The covers are pullbacks of operators

Both faces of a cover are injective, and operators into the two faces which agree in the simplex
factor through the common face.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

variable {a b c n l : ℕ}

/-- Operators with the same vertex numbers are equal. -/
theorem operator_ext {f g : ⦋l⦌ ⟶ ⦋n⦌}
    (e : ∀ i, (f.toOrderHom i : ℕ) = (g.toOrderHom i : ℕ)) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext (e i)))

/-- The vertices of a subinterval. -/
theorem subinterval_val (j k : ℕ) (h : j + k ≤ n) (i : Fin (k + 1)) :
    ((SimplexCategory.subinterval j k h).toOrderHom i : ℕ) = i + j :=
  rfl

/-- The vertices of a face. -/
theorem δ_val (j : Fin (n + 2)) (i : Fin (n + 1)) :
    ((SimplexCategory.δ j).toOrderHom i : ℕ) = if (i : ℕ) < j then (i : ℕ) else i + 1 := by
  change (j.succAbove i : ℕ) = _
  rw [Fin.succAbove]
  split_ifs with h₁ h₂ <;> simp [Fin.lt_def] at * <;> omega

/-- The vertices of an edge. -/
theorem mkOfLe_val (j k : Fin (n + 1)) (h : j ≤ k) (i : Fin 2) :
    ((SimplexCategory.mkOfLe j k h).toOrderHom i : ℕ) = if (i : ℕ) = 0 then (j : ℕ) else k := by
  fin_cases i <;> rfl

/-- The vertices of a triangle. -/
theorem mkOfLeComp_val (j k m : Fin (n + 1)) (h : j ≤ k) (h' : k ≤ m) (i : Fin 3) :
    ((SimplexCategory.mkOfLeComp j k m h h').toOrderHom i : ℕ) =
      if (i : ℕ) = 0 then (j : ℕ) else if (i : ℕ) = 1 then k else m := by
  fin_cases i <;> rfl

/-- The vertices of a composite. -/
theorem comp_val (f : ⦋l⦌ ⟶ ⦋a⦌) (g : ⦋a⦌ ⟶ ⦋n⦌) (i : Fin (l + 1)) :
    ((f ≫ g).toOrderHom i : ℕ) = g.toOrderHom (f.toOrderHom i) :=
  rfl

/-- The properties of the four operators of a cover on vertices: a commutative square of
injections which is a pullback and is jointly surjective. -/
structure IsVertexPullback (θ : ⦋a⦌ ⟶ ⦋n⦌) (φ : ⦋b⦌ ⟶ ⦋n⦌) (γ : ⦋c⦌ ⟶ ⦋a⦌) (δ : ⦋c⦌ ⟶ ⦋b⦌) :
    Prop where
  comm (z : Fin (c + 1)) : θ.toOrderHom (γ.toOrderHom z) = φ.toOrderHom (δ.toOrderHom z)
  inj_left : Function.Injective θ.toOrderHom
  inj_right : Function.Injective φ.toOrderHom
  inj_common : Function.Injective γ.toOrderHom
  inj_common' : Function.Injective δ.toOrderHom
  exists_common (x : Fin (a + 1)) (y : Fin (b + 1)) :
    θ.toOrderHom x = φ.toOrderHom y → ∃ z, γ.toOrderHom z = x ∧ δ.toOrderHom z = y
  exists_face (v : Fin (n + 1)) : (∃ x, θ.toOrderHom x = v) ∨ ∃ y, φ.toOrderHom y = v

/-- Two overlapping intervals form a pullback on vertices. -/
theorem isVertexPullback_interval (p q r : ℕ) :
    IsVertexPullback (SimplexCategory.subinterval 0 (p + q) (by omega : 0 + (p + q) ≤ p + q + r))
      (SimplexCategory.subinterval p (q + r) (by omega : p + (q + r) ≤ p + q + r))
      (SimplexCategory.subinterval p q (le_refl (p + q)))
      (SimplexCategory.subinterval 0 q (by omega : 0 + q ≤ q + r)) := by
  refine ⟨fun z => Fin.ext ?_, fun x y e => Fin.ext ?_, fun x y e => Fin.ext ?_,
    fun x y e => Fin.ext ?_, fun x y e => Fin.ext ?_, fun x y e => ?_, fun v => ?_⟩
  · simp [subinterval_val]
  iterate 4 have := congrArg Fin.val e; simpa [subinterval_val] using this
  · have := congrArg Fin.val e
    simp only [subinterval_val] at this
    have hx : (x : ℕ) < p + q + 1 := x.isLt
    exact ⟨⟨y, show (y : ℕ) < q + 1 by omega⟩, Fin.ext (by simp [subinterval_val]; omega),
      Fin.ext (by simp [subinterval_val])⟩
  · by_cases h : (v : ℕ) ≤ p + q
    · exact Or.inl ⟨⟨v, show (v : ℕ) < p + q + 1 by omega⟩, Fin.ext (by simp [subinterval_val])⟩
    · have hv : (v : ℕ) < p + q + r + 1 := v.isLt
      exact Or.inr ⟨⟨v - p, show (v : ℕ) - p < q + r + 1 by omega⟩, Fin.ext (by simp [subinterval_val]; omega)⟩

/-- The face opposite to an inner vertex and the triangle at that vertex form a pullback on
vertices. -/
theorem isVertexPullback_insert (i : Fin n) :
    IsVertexPullback (SimplexCategory.δ i.castSucc.succ)
      (SimplexCategory.mkOfLeComp i.castSucc.castSucc i.castSucc.succ i.succ.succ
        i.castSucc.castSucc_le_succ (by simp [Fin.le_def]))
      (SimplexCategory.mkOfLe i.castSucc i.succ i.castSucc_le_succ)
      (SimplexCategory.δ 1) := by
  refine ⟨fun z => Fin.ext ?_, fun x y e => Fin.ext ?_, fun x y e => Fin.ext ?_,
    fun x y e => Fin.ext ?_, fun x y e => Fin.ext ?_, fun x y e => ?_, fun v => ?_⟩
  · simp only [δ_val, mkOfLe_val, mkOfLeComp_val, Fin.val_castSucc, Fin.val_succ, Fin.val_one]
    grind
  iterate 4
    have := congrArg Fin.val e
    have hx := x.isLt
    have hy := y.isLt
    simp only [δ_val, mkOfLe_val, mkOfLeComp_val, Fin.val_castSucc, Fin.val_succ, Fin.val_one,
      SimplexCategory.len_mk] at this hx hy
    split_ifs at this <;> omega
  · have h := congrArg Fin.val e
    simp only [δ_val, mkOfLeComp_val, Fin.val_castSucc, Fin.val_succ] at h
    refine ⟨⟨min (y : ℕ) 1, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, Fin.ext ?_, Fin.ext ?_⟩ <;>
      simp only [δ_val, mkOfLe_val, Fin.val_castSucc, Fin.val_succ, Fin.val_one] <;>
      split_ifs at h ⊢ <;> omega
  · by_cases h : (v : ℕ) = i + 1
    · exact Or.inr ⟨1, Fin.ext (by simp [mkOfLeComp_val, h])⟩
    · have hv : (v : ℕ) < n + 2 := v.isLt
      refine Or.inl ⟨⟨if (v : ℕ) < i + 1 then v else v - 1,
        show _ < n + 1 by split_ifs <;> omega⟩, Fin.ext ?_⟩
      simp only [δ_val, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega

/-- A face in two pullbacks on vertices can be cancelled. -/
theorem IsVertexPullback.cancel {e t : ℕ} {θ : ⦋a⦌ ⟶ ⦋n⦌} {ψ : ⦋t⦌ ⟶ ⦋n⦌} {γ' : ⦋e⦌ ⟶ ⦋a⦌}
    {δ' : ⦋e⦌ ⟶ ⦋t⦌} {α : ⦋c⦌ ⟶ ⦋b⦌} {β : ⦋t⦌ ⟶ ⦋b⦌} {ε : ⦋e⦌ ⟶ ⦋c⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌}
    {γ : ⦋c⦌ ⟶ ⦋a⦌} (h : IsVertexPullback θ ψ γ' δ') (h' : IsVertexPullback α β ε δ')
    (hψ : ∀ v, φ.toOrderHom (β.toOrderHom v) = ψ.toOrderHom v)
    (hγ : ∀ z, θ.toOrderHom (γ.toOrderHom z) = φ.toOrderHom (α.toOrderHom z))
    (hε : ∀ w, γ.toOrderHom (ε.toOrderHom w) = γ'.toOrderHom w)
    (inj : Function.Injective γ.toOrderHom) : IsVertexPullback θ φ γ α := by
  have key : ∀ x y, θ.toOrderHom x = φ.toOrderHom y →
      ∃ z, γ.toOrderHom z = x ∧ α.toOrderHom z = y := fun x y hxy => by
    obtain ⟨z, rfl⟩ | ⟨v, rfl⟩ := h'.exists_face y
    · exact ⟨z, h.inj_left ((hγ z).trans hxy.symm), rfl⟩
    · obtain ⟨w, rfl, rfl⟩ := h.exists_common x v (hxy.trans (hψ v))
      exact ⟨ε.toOrderHom w, hε w, h'.comm w⟩
  refine ⟨hγ, h.inj_left, fun y y' hy => ?_, inj, h'.inj_left, key, fun v => ?_⟩
  · obtain ⟨z, rfl⟩ | ⟨v, rfl⟩ := h'.exists_face y
    · obtain ⟨z', hz, rfl⟩ := key _ y' ((hγ z).trans hy)
      rw [inj hz]
    · obtain ⟨z', rfl⟩ | ⟨v', rfl⟩ := h'.exists_face y'
      · obtain ⟨z, hz, hz'⟩ := key _ (β.toOrderHom v) ((hγ z').trans hy.symm)
        rw [← hz', inj hz]
      · rw [hψ, hψ] at hy
        rw [h.inj_right hy]
  · obtain ⟨x, hx⟩ | ⟨y, hy⟩ := h.exists_face v
    · exact Or.inl ⟨x, hx⟩
    · exact Or.inr ⟨_, (hψ y).trans hy⟩

/-- Every cover is a pullback on vertices. -/
theorem IsCover.isVertexPullback {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌} {δ : ⦋c⦌ ⟶ ⦋b⦌}
    (h : IsCover θ φ γ δ) : IsVertexPullback θ φ γ δ := by
  induction h with
  | interval p q r => exact isVertexPullback_interval p q r
  | insert i => exact isVertexPullback_insert i
  | symm _ ih =>
    exact ⟨fun z => (ih.comm z).symm, ih.inj_right, ih.inj_left, ih.inj_common', ih.inj_common,
      fun x y e => (ih.exists_common y x e.symm).imp fun _ => And.symm,
      fun v => (ih.exists_face v).symm⟩
  | @cancel a b c e t n θ ψ γ' δ' α β ε φ γ _ _ hψ hγ hε inj ih ih' =>
    exact ih.cancel ih'
      (fun v => congrArg (fun k : ⦋t⦌ ⟶ ⦋n⦌ => k.toOrderHom v) hψ)
      (fun z => congrArg (fun k : ⦋c⦌ ⟶ ⦋n⦌ => k.toOrderHom z) hγ)
      (fun w => congrArg (fun k : ⦋e⦌ ⟶ ⦋a⦌ => k.toOrderHom w) hε) inj

/-- The faces of a cover agree on the common face. -/
theorem IsCover.comp_eq {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌} {δ : ⦋c⦌ ⟶ ⦋b⦌}
    (h : IsCover θ φ γ δ) : γ ≫ θ = δ ≫ φ :=
  operator_ext fun z => congrArg Fin.val (h.isVertexPullback.comm z)

/-- The first face of a cover is injective. -/
theorem IsCover.eq_of_comp_left {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌} {δ : ⦋c⦌ ⟶ ⦋b⦌}
    (h : IsCover θ φ γ δ) {f g : ⦋l⦌ ⟶ ⦋a⦌} (e : f ≫ θ = g ≫ θ) : f = g :=
  operator_ext fun x => congrArg Fin.val
    (h.isVertexPullback.inj_left (congrArg (fun k : ⦋l⦌ ⟶ ⦋n⦌ => k.toOrderHom x) e))

/-- The second face of a cover is injective. -/
theorem IsCover.eq_of_comp_right {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌} {δ : ⦋c⦌ ⟶ ⦋b⦌}
    (h : IsCover θ φ γ δ) {f g : ⦋l⦌ ⟶ ⦋b⦌} (e : f ≫ φ = g ≫ φ) : f = g :=
  h.symm.eq_of_comp_left e

/-- Operators into the two faces which agree in the simplex factor through the common face. -/
theorem IsCover.exists_comp_eq {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌}
    {δ : ⦋c⦌ ⟶ ⦋b⦌} (h : IsCover θ φ γ δ) (f : ⦋l⦌ ⟶ ⦋a⦌) (g : ⦋l⦌ ⟶ ⦋b⦌)
    (e : f ≫ θ = g ≫ φ) : ∃ ν : ⦋l⦌ ⟶ ⦋c⦌, ν ≫ γ = f ∧ ν ≫ δ = g := by
  choose ν hf hg using fun x => h.isVertexPullback.exists_common (f.toOrderHom x) (g.toOrderHom x)
    (congrArg (fun k : ⦋l⦌ ⟶ ⦋n⦌ => k.toOrderHom x) e)
  refine ⟨SimplexCategory.mkHom ⟨ν, fun x y hxy => ?_⟩, operator_ext fun x => congrArg Fin.val
    (hf x), operator_ext fun x => congrArg Fin.val (hg x)⟩
  by_contra hlt
  have hle := γ.toOrderHom.monotone (le_of_lt (not_le.1 hlt))
  rw [hf, hf] at hle
  exact hlt (le_of_eq (h.isVertexPullback.inj_common ((hf x).trans
    ((le_antisymm (f.toOrderHom.monotone hxy) hle).trans (hf y).symm))))

end HigherCat.PointedMorita
