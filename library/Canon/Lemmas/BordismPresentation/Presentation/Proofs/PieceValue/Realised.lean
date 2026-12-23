/-
The values of all pieces, from slabs with every pattern of feet.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.PieceValue.Feet
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.ExistsTranslate
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.SlabExists
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.ValueTransport

/-!
# All pieces are translates of pieces of slabs

An assignment on classes which composes and has the values of diffeomorphisms takes the values of
translated pieces together.  A piece of index one is a translate of that of every slab on its
surface whose component at the critical point meets the components of its feet and no other, a
birth of that of every slab of index zero, and the indices two and three follow by reversal.  So
such an assignment, right on pieces of slabs, is right on all pieces for which slabs are given.

## Main results

* `BordismPresentation.Surgery.Rules.apply_eq_el_of_isTranslate`.
* `BordismPresentation.Surgery.exists_isTranslate_joinSlab`,
  `BordismPresentation.Surgery.exists_isTranslate_birthSlab`.
* `BordismPresentation.Surgery.Rules.apply_eq_el_of_slabs`.
-/

open scoped Manifold ContDiff Topology
open Set Filter CategoryTheory BordismB
open BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

universe v u

variable {L M L' M' : ClosedOrientedManifold 2}

/-- A Morse function with one critical point, of index one, has a piece of index one. -/
theorem exists_isSlabPiece_one {W : BordismB L M} {f : W.carrier → ℝ} {a b : ℝ} {p : W.carrier}
    (h : IsMorseFunctionOn W f a b)
    (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = {p})
    (hi : HasIndexAt (𝓡∂ (2 + 1)) f p 1 2) :
    ∃ γ hb, IsSlabPiece W f p (Piece.one γ hb : Piece (Hom.mk W : L ⟶ M)) := by
  obtain ⟨γ, hb, hγ⟩ := exists_isBelt_of_hasIndexAt h hC hi
  refine ⟨γ, hb, rfl, hi, fun γ' hγ' => by simp [Piece.inCircle] at hγ', fun γ' hγ' => ?_⟩
  obtain rfl : γ = γ' := by simpa [Piece.outCircle] using hγ'
  exact hγ

/-- **A piece of index one is a translate of a slab's** when the component of the critical point
meets the components of its feet and no other. -/
theorem exists_isTranslate_joinSlab {x : L ⟶ M} {γ : C(Circle, M.carrier)} (hb : IsBelt x γ)
    {W₀ : BordismB L M} {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}
    (hxW : x = Hom.mk W₀) (hW₀ : IsBeltAt W₀ d γ) {W : BordismB L M'} {f : W.carrier → ℝ}
    {a b : ℝ} {p : W.carrier} (h : IsMorseFunctionOn W f a b)
    (hC : {z | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f z} = {p})
    (hi : HasIndexAt (𝓡∂ (2 + 1)) f p 1 2)
    (hfeet : ∀ i, W.inEnd (d i 0) ∈ connectedComponent p)
    (honly : ∀ w, W.inEnd w ∈ connectedComponent p →
      w ∈ connectedComponent (d false 0) ∨ w ∈ connectedComponent (d true 0)) :
    ∃ γ' hb', IsSlabPiece W f p (Piece.one γ' hb' : Piece (Hom.mk W : L ⟶ M')) ∧
      ∃ g₁ hg₁ g₂ hg₂, (Piece.one γ' hb' : Piece (Hom.mk W : L ⟶ M')).IsTranslate g₁ hg₁ g₂ hg₂
        (Piece.one γ hb) := by
  obtain ⟨γ', hb', hQ⟩ := exists_isSlabPiece_one h hC hi
  refine ⟨γ', hb', hQ, ?_⟩
  obtain ⟨W', d', hW'x, hW'⟩ := exists_isBeltAt hb'
  obtain ⟨e₀, -, ⟨ε₁, hε₁, hψi⟩, ε₂, hε₂, hψo⟩ := Hom.mk_eq_mk_iff.1 hW'x
  let ψ := e₀.toHomeomorph
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  obtain ⟨u, hu⟩ := (hQ.outCircle γ' rfl).exists_mem_connectedComponent
  -- components of the two representatives
  have hmap : ∀ {w z : W.carrier}, w ∈ connectedComponent z → ψ w ∈ connectedComponent (ψ z) :=
    fun hwz => ψ.continuous.image_connectedComponent_subset _ ⟨_, hwz, rfl⟩
  have hmap' : ∀ {w z : W.carrier}, ψ w ∈ connectedComponent (ψ z) → w ∈ connectedComponent z :=
    fun {w z} hwz => by
      simpa using ψ.symm.continuous.image_connectedComponent_subset _ ⟨_, hwz, rfl⟩
  have hin : ∀ z, ψ (W.inEnd z) = W'.inEnd z := fun z =>
    hψi (Manifold.halfLineMk 0, z) (by rw [h0]; exact hε₁)
  have hout : ∀ z, ψ (W.outEnd z) = W'.outEnd z := fun z =>
    hψo (Manifold.halfLineMk 0, z) (by rw [h0]; exact hε₂)
  have hfeet' : ∀ i, W.inEnd (d' i 0) ∈ connectedComponent p := fun i => by
    have h1 := IsBeltAt.inEnd_foot_mem_connectedComponent hW' i u
    rw [← hin, ← hout] at h1
    exact connectedComponent_eq hu ▸ hmap' h1
  have hcases : (d false 0 ∈ connectedComponent (d' false 0) ∧
        d true 0 ∈ connectedComponent (d' true 0)) ∨
      (d true 0 ∈ connectedComponent (d' false 0) ∧
        d false 0 ∈ connectedComponent (d' true 0)) := by
    have hF := honly _ (hfeet' false)
    have hT := honly _ (hfeet' true)
    simp only [← connectedComponent_eq_iff_mem] at hF hT ⊢
    by_cases huv : connectedComponent (d false 0) = connectedComponent (d true 0)
    · rcases hF with hF | hF <;> rcases hT with hT | hT <;>
        simp [hF, hT, huv]
    rcases hF with hF | hF <;> rcases hT with hT | hT
    swap
    · exact Or.inl ⟨hF.symm, hT.symm⟩
    swap
    · exact Or.inr ⟨hF.symm, hT.symm⟩
    all_goals exfalso
    -- both feet in one component: the handle would not join the two given ones
    all_goals
      have hlc : LocallyConnectedSpace L.carrier :=
        ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
      have hS : ∀ z : L.carrier, IsClopen (connectedComponent z) := fun z =>
        ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
      have hjoin : ∀ i j, W'.inEnd (d i 0) ∈ connectedComponent (W'.inEnd (d j 0)) :=
        fun i j => by
          rw [← hin, ← hin]
          exact hmap (connectedComponent_eq (hfeet j) ▸ hfeet i)
    · exact huv (connectedComponent_eq_iff_mem.2 (IsBeltAt.mem_of_mem_connectedComponent hW'
        (hS (d false 0)) (iff_of_true (connectedComponent_eq_iff_mem.1 hF)
          (connectedComponent_eq_iff_mem.1 hT)) (hjoin true false) mem_connectedComponent)).symm
    · exact huv (connectedComponent_eq_iff_mem.2 (IsBeltAt.mem_of_mem_connectedComponent hW'
        (hS (d true 0)) (iff_of_true (connectedComponent_eq_iff_mem.1 hF)
          (connectedComponent_eq_iff_mem.1 hT)) (hjoin false true) mem_connectedComponent))
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact exists_isTranslate_one hb' hb hW'x hW' hxW hW₀ (Diffeomorph.refl (𝓡 2) L.carrier ∞)
      (preserves_refl L) (Bool.forall_bool.2 ⟨h1, h2⟩)
  · exact exists_isTranslate_one hb' hb hW'x hW'.swap hxW hW₀
      (Diffeomorph.refl (𝓡 2) L.carrier ∞) (preserves_refl L) (Bool.forall_bool.2 ⟨h2, h1⟩)

/-- **A birth is a translate of a slab's** of index zero on the same surface. -/
theorem exists_isTranslate_birthSlab {x : L ⟶ M} (hb : IsBirth x) {W : BordismB L M'}
    {f : W.carrier → ℝ} {a b : ℝ} {p : W.carrier} (h : IsMorseFunctionOn W f a b)
    (hC : {z | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f z} = {p})
    (hi : HasIndexAt (𝓡∂ (2 + 1)) f p 0 3) :
    ∃ hb', IsSlabPiece W f p (Piece.zero hb' : Piece (Hom.mk W : L ⟶ M')) ∧
      ∃ g₁ hg₁ g₂ hg₂, (Piece.zero hb' : Piece (Hom.mk W : L ⟶ M')).IsTranslate g₁ hg₁ g₂ hg₂
        (Piece.zero hb) :=
  ⟨isBirth_of_hasIndexAt h hC hi, ⟨rfl, hi, fun γ hγ => by simp [Piece.inCircle] at hγ,
      fun γ hγ => by simp [Piece.outCircle] at hγ⟩,
    _, preserves_refl L, exists_isTranslate_zero _ hb (Diffeomorph.refl (𝓡 2) L.carrier ∞)
      (preserves_refl L)⟩

namespace Rules

variable {D : Type u} [Category.{v} D] (R : Rules D)

/-- **Translated pieces have their values together.**  If a multiplicative assignment with the
values of the diffeomorphisms has the value of a piece, it has that of every translate. -/
theorem apply_eq_el_of_isTranslate
    (G : ∀ {L M : ClosedOrientedManifold 2}, (L ⟶ M) → (R.obj L ⟶ R.obj M))
    (hcomp : ∀ {L M N : ClosedOrientedManifold 2} (x : L ⟶ M) (y : M ⟶ N),
      G (x ≫ y) = G x ≫ G y)
    (hdiffeo : ∀ {L M : ClosedOrientedManifold 2} (x : L ⟶ M)
      (hx : Generation.diffeoClasses 2 x), G x = R.map x hx)
    {x : L ⟶ M} {x' : L' ⟶ M'} {Q : Piece x} {P : Piece x'}
    {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier} {hf : L.orientation.Preserves L'.orientation f}
    {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier} {hg : M.orientation.Preserves M'.orientation g}
    (h : Q.IsTranslate f hf g hg P) (hQ : G x = R.el Q) : G x' = R.el P := by
  have e := R.natural f hf g hg Q P h.comm h.index_eq h.inCircle h.outCircle
  have e' := congrArg (fun z => G z) h.comm
  simp only [hcomp, hdiffeo _ (Generation.diffeoClasses.ofDiffeo g hg),
    hdiffeo _ (Generation.diffeoClasses.ofDiffeo f hf), hQ] at e'
  have e'' := congrArg
    (R.map _ (Generation.diffeoClasses.ofDiffeo f.symm (preserves_symm f hf)) ≫ ·) (e'.symm.trans e)
  simpa only [← Category.assoc, R.map_symm_comp_map f hf, Category.id_comp] using e''

/-- **All pieces have their values** under a multiplicative assignment which has those of the
diffeomorphisms and of the pieces of slabs, once every surface has slabs of index zero, and of
index one with feet in any two components. -/
theorem apply_eq_el_of_slabs
    (hjoin : ∀ (L : ClosedOrientedManifold 2) (u v : L.carrier),
      ∃ (M : ClosedOrientedManifold 2) (W : BordismB L M) (f : W.carrier → ℝ) (p : W.carrier),
        IsMorseFunctionOn W f (-1) 1 ∧
        {z | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f z} = {p} ∧
        HasIndexAt (𝓡∂ (2 + 1)) f p 1 2 ∧ W.inEnd u ∈ connectedComponent p ∧
        W.inEnd v ∈ connectedComponent p ∧
        ∀ w, W.inEnd w ∈ connectedComponent p →
          w ∈ connectedComponent u ∨ w ∈ connectedComponent v)
    (hbirth : ∀ L : ClosedOrientedManifold 2,
      ∃ (M : ClosedOrientedManifold 2) (W : BordismB L M) (f : W.carrier → ℝ) (p : W.carrier),
        IsMorseFunctionOn W f (-1) 1 ∧
        {z | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f z} = {p} ∧
        HasIndexAt (𝓡∂ (2 + 1)) f p 0 3)
    (G : ∀ {L M : ClosedOrientedManifold 2}, (L ⟶ M) → (R.obj L ⟶ R.obj M))
    (hcomp : ∀ {L M N : ClosedOrientedManifold 2} (x : L ⟶ M) (y : M ⟶ N),
      G (x ≫ y) = G x ≫ G y)
    (hdiffeo : ∀ {L M : ClosedOrientedManifold 2} (x : L ⟶ M)
      (hx : Generation.diffeoClasses 2 x), G x = R.map x hx)
    (hslab : ∀ {L M : ClosedOrientedManifold 2} {x : L ⟶ M} (P : Piece x) {W : BordismB L M}
      {f : W.carrier → ℝ} {p : W.carrier} {a b : ℝ}, IsMorseFunctionOn W f a b →
      {z | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f z} = {p} → IsSlabPiece W f p P →
      G x = R.el P)
    {x : L ⟶ M} (P : Piece x) : G x = R.el P := by
  cases P with
  | zero hb =>
    obtain ⟨N, W, f, p, h, hC, hi⟩ := hbirth L
    obtain ⟨hb', hQ, g₁, hg₁, g₂, hg₂, ht⟩ := exists_isTranslate_birthSlab hb h hC hi
    exact R.apply_eq_el_of_isTranslate G hcomp hdiffeo ht (hslab _ h hC hQ)
  | one γ hb =>
    obtain ⟨W₀, d, hxW, hW₀⟩ := exists_isBeltAt hb
    obtain ⟨N, W, f, p, h, hC, hi, hu, hv, honly⟩ := hjoin L (d false 0) (d true 0)
    obtain ⟨γ', hb', hQ, g₁, hg₁, g₂, hg₂, ht⟩ := exists_isTranslate_joinSlab hb hxW hW₀ h hC hi
      (Bool.forall_bool.2 ⟨hu, hv⟩) honly
    exact R.apply_eq_el_of_isTranslate G hcomp hdiffeo ht (hslab _ h hC hQ)
  | two γ hb =>
    obtain ⟨W₀, d, hxW, hW₀⟩ := exists_isBeltAt hb
    obtain ⟨N, W, f, p, h, hC, hi, hu, hv, honly⟩ := hjoin M (d false 0) (d true 0)
    obtain ⟨γ', hb', hQ, g₁, hg₁, g₂, hg₂, ht⟩ := exists_isTranslate_joinSlab hb hxW hW₀ h hC hi
      (Bool.forall_bool.2 ⟨hu, hv⟩) honly
    have hrev : (Hom.reverse (Hom.mk W.reverse) : M ⟶ N) = Hom.mk W := by
      rw [← Hom.reverse_mk, Hom.reverse_reverse]
    let Q : Piece (Hom.mk W.reverse : N ⟶ M) :=
      .two γ' ((congrArg (fun z : M ⟶ N => IsBelt z γ') hrev).mpr hb')
    refine R.apply_eq_el_of_isTranslate G hcomp hdiffeo (Q := Q) (f := g₂) (hf := hg₂) (g := g₁)
      (hg := hg₁) ⟨comm_of_reverse (by rw [hrev]; exact ht.comm), rfl, ht.outCircle, .none⟩
      (hslab Q h.reverse (criticalPoints_reverse hC (-1 + 1))
        ⟨rfl, hi.const_sub (-1 + 1), fun γ₁ hγ₁ => ?_,
          fun γ₁ hγ₁ => by simp [Q, Piece.outCircle] at hγ₁⟩)
    obtain rfl : γ' = γ₁ := by simpa [Q, Piece.inCircle] using hγ₁
    have h1 := (hQ.outCircle γ' rfl).add_const (-(-1 + 1))
    rwa [show (fun z => f z + -(-1 + 1)) = fun z => -(-1 + 1 - f z) from funext fun z => by ring]
      at h1
  | three hb =>
    obtain ⟨N, W, f, p, h, hC, hi⟩ := hbirth M
    obtain ⟨hb', hQ, g₁, hg₁, g₂, hg₂, ht⟩ := exists_isTranslate_birthSlab hb h hC hi
    have hrev : (Hom.reverse (Hom.mk W.reverse) : M ⟶ N) = Hom.mk W := by
      rw [← Hom.reverse_mk, Hom.reverse_reverse]
    let Q : Piece (Hom.mk W.reverse : N ⟶ M) :=
      .three ((congrArg (fun z : M ⟶ N => IsBirth z) hrev).mpr hb')
    exact R.apply_eq_el_of_isTranslate G hcomp hdiffeo (Q := Q) (f := g₂) (hf := hg₂) (g := g₁)
      (hg := hg₁) ⟨comm_of_reverse (by rw [hrev]; exact ht.comm), rfl, .none, .none⟩
      (hslab Q h.reverse (criticalPoints_reverse hC (-1 + 1))
        ⟨rfl, hi.const_sub (-1 + 1), fun γ₁ hγ₁ => by simp [Q, Piece.inCircle] at hγ₁,
          fun γ₁ hγ₁ => by simp [Q, Piece.outCircle] at hγ₁⟩)

end Rules

end BordismPresentation.Surgery
