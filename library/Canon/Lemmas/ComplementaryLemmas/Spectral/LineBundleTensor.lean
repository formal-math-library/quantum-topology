import Canon.AlgebraicGeometry.Spectral.Picard

/-!
# Line bundles and invertible sheaves are stable under tensor product and pullback

`AlgebraicGeometry.Spectral.QCohStacks` carries the quasi-coherent sheaves on the spectral
Deligne–Mumford stacks with their tensor products and pullbacks. From its laws alone:

* tensor products and pullbacks of line bundles are line bundles, and the same for invertible
  sheaves;
* the tensor product restricts to a map `K(X) × K(X) → K(X)` and the pullback along `f : U → X` to a
  map `K(X) → K(U)` of simplicial sets, for `K` the line bundles, the invertible sheaves, or all
  sheaves, each with the equivalences as edges.

So the group law of a Picard space and its transition maps can be compared with the tensor product
and the pullback inside `K(X)`, where no zero sheaf makes the comparison void.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace ComplementaryLemmas.Spectral

section Equivalences

variable {X Y : SSet.{w}}

/-- Every vertex is equivalent to itself. -/
theorem areEquivalent_refl (x : X _⦋0⦌) : SSet.AreEquivalent x x := ⟨Iso.refl _⟩

/-- Equivalence of vertices is symmetric. -/
theorem areEquivalent_symm {x y : X _⦋0⦌} (h : SSet.AreEquivalent x y) : SSet.AreEquivalent y x :=
  h.map Iso.symm

/-- Equivalence of vertices is transitive. -/
theorem areEquivalent_trans {x y z : X _⦋0⦌} (h : SSet.AreEquivalent x y)
    (h' : SSet.AreEquivalent y z) : SSet.AreEquivalent x z :=
  h.elim fun e => h'.map fun e' => e ≪≫ e'

/-- An edge of a product with invertible components is invertible. -/
theorem nonempty_invStruct_prod {s : X _⦋1⦌} {t : Y _⦋1⦌}
    (h : Nonempty (SSet.Edge.mk' s).InvStruct) (h' : Nonempty (SSet.Edge.mk' t).InvStruct) :
    Nonempty (SSet.Edge.mk' (X := X ⊗ Y) (s, t)).InvStruct := by
  obtain ⟨I⟩ := h
  obtain ⟨J⟩ := h'
  exact ⟨{
    inv := SSet.Edge.mk (X := X ⊗ Y) (I.inv.edge, J.inv.edge)
      (Prod.ext I.inv.src_eq J.inv.src_eq) (Prod.ext I.inv.tgt_eq J.inv.tgt_eq)
    homInvId := SSet.Edge.CompStruct.mk (X := X ⊗ Y) (I.homInvId.simplex, J.homInvId.simplex)
      (Prod.ext I.homInvId.d₂ J.homInvId.d₂) (Prod.ext I.homInvId.d₀ J.homInvId.d₀)
      (Prod.ext I.homInvId.d₁ J.homInvId.d₁)
    invHomId := SSet.Edge.CompStruct.mk (X := X ⊗ Y) (I.invHomId.simplex, J.invHomId.simplex)
      (Prod.ext I.invHomId.d₂ J.invHomId.d₂) (Prod.ext I.invHomId.d₀ J.invHomId.d₀)
      (Prod.ext I.invHomId.d₁ J.invHomId.d₁) }⟩

/-- A map `F : X ⟶ Y` that sends the vertices in `S` into `T` maps the subcategory of `X` on `S`
and its equivalences into the subcategory of `Y` on `T` and its equivalences. -/
theorem equivalenceCore_le_preimage (F : X ⟶ Y) {S : X _⦋0⦌ → Prop} {T : Y _⦋0⦌ → Prop}
    (h : ∀ x, S x → T (F.app _ x)) :
    X.equivalenceCore S ≤ (Y.equivalenceCore T).preimage F := by
  intro n σ hσ
  refine ⟨fun f => ?_, fun f => ?_⟩
  · have := h _ (hσ.1 f)
    rwa [NatTrans.naturality_apply] at this
  · obtain ⟨I⟩ := hσ.2 f
    exact ⟨(I.map F).ofEq (NatTrans.naturality_apply F f.op σ)⟩

/-- For a class `S` of vertices stable under a map `m : X × X ⟶ X`, the map `m` sends pairs of
simplices of the subcategory on `S` and its equivalences to simplices of that subcategory. -/
theorem range_tensor_equivalenceCore_le (m : X ⊗ X ⟶ X) {S : X _⦋0⦌ → Prop}
    (h : ∀ x y, S x → S y → S (m.app _ (x, y))) :
    SSet.Subcomplex.range (((X.equivalenceCore S).ι ⊗ₘ (X.equivalenceCore S).ι) ≫ m) ≤
      X.equivalenceCore S := by
  rintro n _ ⟨⟨σ, τ⟩, rfl⟩
  have nat {k : SimplexCategory} (f : k ⟶ n.unop) : m.app _ (X.map f.op σ.1, X.map f.op τ.1) =
      X.map f.op (m.app n (σ.1, τ.1)) :=
    ConcreteCategory.congr_hom (m.naturality f.op) ((σ.1, τ.1) : (X ⊗ X).obj n)
  refine ⟨fun f => ?_, fun f => ?_⟩
  · exact (congrArg S (nat f)).mp (h _ _ (σ.2.1 f) (τ.2.1 f))
  · obtain ⟨I⟩ := nonempty_invStruct_prod (σ.2.2 f) (τ.2.2 f)
    exact ⟨(I.map m).ofEq (nat f)⟩

end Equivalences

variable (C : AlgebraicGeometry.Spectral.QCohStacks.{w})

section Laws

variable {C} {X Y U : C.dmStacks _⦋0⦌}

/-- Tensor products of equivalent sheaves are equivalent. -/
theorem areEquivalent_tensor {L L' M M' : C.qcoh X _⦋0⦌} (h : SSet.AreEquivalent L L')
    (h' : SSet.AreEquivalent M M') :
    SSet.AreEquivalent ((C.tensor X).app _ (L, M)) ((C.tensor X).app _ (L', M')) :=
  areEquivalent_map (C.tensor X) (areEquivalent_prodMk h h')

/-- The structure sheaf is a line bundle. -/
theorem isLineBundle_structureSheaf (X : C.dmStacks _⦋0⦌) :
    C.IsLineBundle X (C.structureSheaf X) :=
  ⟨X, SSet.Edge.id X, C.isEtaleSurjection_id X, C.pullback_structureSheaf _⟩

/-- The structure sheaf is an invertible sheaf. -/
theorem isInvertibleSheaf_structureSheaf (X : C.dmStacks _⦋0⦌) :
    C.IsInvertibleSheaf X (C.structureSheaf X) :=
  ⟨C.structureSheaf X, C.tensor_structureSheaf X _⟩

/-- If `f : U → X` trivialises `L` then so does every `V → U → X`. -/
theorem areEquivalent_pullback_structureSheaf {V : C.dmStacks _⦋0⦌} {g : SSet.Edge V U}
    {f : SSet.Edge U X} {h : SSet.Edge V X} (c : SSet.Edge.CompStruct g f h) {L : C.qcoh X _⦋0⦌}
    (hL : SSet.AreEquivalent ((C.pullback f).app _ L) (C.structureSheaf U)) :
    SSet.AreEquivalent ((C.pullback h).app _ L) (C.structureSheaf V) :=
  areEquivalent_trans (C.pullback_comp c L)
    (areEquivalent_trans (areEquivalent_map _ hL) (C.pullback_structureSheaf g))

/-- The tensor product of two line bundles is a line bundle: both are trivial on a common étale
surjection, a base change of one along the other. -/
theorem isLineBundle_tensor {L M : C.qcoh X _⦋0⦌} (hL : C.IsLineBundle X L)
    (hM : C.IsLineBundle X M) : C.IsLineBundle X ((C.tensor X).app _ (L, M)) := by
  obtain ⟨U, f, hf, hfL⟩ := hL
  obtain ⟨V, g, hg, hgM⟩ := hM
  obtain ⟨W, f', g', h, hf', ⟨c⟩, ⟨c'⟩⟩ := C.exists_baseChange f g hf
  refine ⟨W, h, C.isEtaleSurjection_comp c hg hf', ?_⟩
  exact areEquivalent_trans (C.pullback_tensor h L M) (areEquivalent_trans
    (areEquivalent_tensor (areEquivalent_pullback_structureSheaf c' hfL)
      (areEquivalent_pullback_structureSheaf c hgM)) (C.tensor_structureSheaf W _))

/-- The pullback of a line bundle along any map is a line bundle. -/
theorem isLineBundle_pullback (g : SSet.Edge Y X) {L : C.qcoh X _⦋0⦌} (hL : C.IsLineBundle X L) :
    C.IsLineBundle Y ((C.pullback g).app _ L) := by
  obtain ⟨U, f, hf, hfL⟩ := hL
  obtain ⟨V, f', g', h, hf', ⟨c⟩, ⟨c'⟩⟩ := C.exists_baseChange f g hf
  exact ⟨V, f', hf', areEquivalent_trans (areEquivalent_symm (C.pullback_comp c L))
    (areEquivalent_pullback_structureSheaf c' hfL)⟩

/-- The tensor product of two invertible sheaves is invertible, with inverse `M⁻¹ ⊗ L⁻¹`. -/
theorem isInvertibleSheaf_tensor {L M : C.qcoh X _⦋0⦌} (hL : C.IsInvertibleSheaf X L)
    (hM : C.IsInvertibleSheaf X M) : C.IsInvertibleSheaf X ((C.tensor X).app _ (L, M)) := by
  obtain ⟨L', hL'⟩ := hL
  obtain ⟨M', hM'⟩ := hM
  refine ⟨(C.tensor X).app _ (M', L'), areEquivalent_trans (C.tensor_assoc X L M _) ?_⟩
  refine areEquivalent_trans (areEquivalent_tensor (areEquivalent_refl L) ?_) hL'
  refine areEquivalent_trans (areEquivalent_symm (C.tensor_assoc X M M' L')) ?_
  refine areEquivalent_trans (areEquivalent_tensor hM' (areEquivalent_refl L')) ?_
  exact areEquivalent_trans (C.tensor_comm X _ _) (C.tensor_structureSheaf X L')

/-- The pullback of an invertible sheaf along any map is invertible. -/
theorem isInvertibleSheaf_pullback (g : SSet.Edge Y X) {L : C.qcoh X _⦋0⦌}
    (hL : C.IsInvertibleSheaf X L) : C.IsInvertibleSheaf Y ((C.pullback g).app _ L) := by
  obtain ⟨L', hL'⟩ := hL
  exact ⟨(C.pullback g).app _ L', areEquivalent_trans
    (areEquivalent_symm (C.pullback_tensor g L L'))
    (areEquivalent_trans (areEquivalent_map _ hL') (C.pullback_structureSheaf g))⟩

end Laws

variable {X Y : C.dmStacks _⦋0⦌}

/-- The tensor product maps `Pic(X) × Pic(X)` into `Pic(X)`. -/
theorem range_tensor_lineBundles_le (X : C.dmStacks _⦋0⦌) :
    SSet.Subcomplex.range (((C.lineBundles X).ι ⊗ₘ (C.lineBundles X).ι) ≫ C.tensor X) ≤
      C.lineBundles X :=
  range_tensor_equivalenceCore_le _ fun _ _ => isLineBundle_tensor

/-- The tensor product maps `Pic^♮(X) × Pic^♮(X)` into `Pic^♮(X)`. -/
theorem range_tensor_invertibleSheaves_le (X : C.dmStacks _⦋0⦌) :
    SSet.Subcomplex.range (((C.invertibleSheaves X).ι ⊗ₘ (C.invertibleSheaves X).ι) ≫
      C.tensor X) ≤ C.invertibleSheaves X :=
  range_tensor_equivalenceCore_le _ fun _ _ => isInvertibleSheaf_tensor

/-- The pullback along `f : Y → X` maps `Pic(X)` into `Pic(Y)`. -/
theorem lineBundles_le_preimage_pullback (f : SSet.Edge Y X) :
    C.lineBundles X ≤ (C.lineBundles Y).preimage (C.pullback f) :=
  equivalenceCore_le_preimage _ fun _ => isLineBundle_pullback f

/-- The pullback along `f : Y → X` maps `Pic^♮(X)` into `Pic^♮(Y)`. -/
theorem invertibleSheaves_le_preimage_pullback (f : SSet.Edge Y X) :
    C.invertibleSheaves X ≤ (C.invertibleSheaves Y).preimage (C.pullback f) :=
  equivalenceCore_le_preimage _ fun _ => isInvertibleSheaf_pullback f

/-- Every line bundle is an invertible sheaf: its evaluation `L ⊗ L^∨ → O_X` is an equivalence,
since it is one on an étale surjection that trivialises `L`. -/
theorem isInvertibleSheaf_of_isLineBundle {L : C.qcoh X _⦋0⦌} (hL : C.IsLineBundle X L) :
    C.IsInvertibleSheaf X L := by
  obtain ⟨U, f, hf, hfL⟩ := hL
  obtain ⟨α, β, e⟩ := C.pullback_ev f L hf hfL
  have h₁ : IsIso (SSet.Truncated.HomotopyCategory.homMk
      (C.ev U ((C.pullback f).app _ L)).toTruncated) := C.isIso_ev U _ hfL
  have h₂ : IsIso (SSet.Truncated.HomotopyCategory.homMk
      ((C.ev X L).map (C.pullback f)).toTruncated) := by
    rw [← Iso.eq_comp_inv] at e
    rw [e]
    infer_instance
  have h₃ : IsIso (SSet.Truncated.HomotopyCategory.homMk (C.ev X L).toTruncated) :=
    C.isIso_of_isIso_pullback f hf _ h₂
  exact ⟨C.dual X L, ⟨asIso (SSet.Truncated.HomotopyCategory.homMk (C.ev X L).toTruncated)⟩⟩

end ComplementaryLemmas.Spectral
