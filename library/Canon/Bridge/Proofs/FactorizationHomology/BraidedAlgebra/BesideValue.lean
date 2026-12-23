/-
Two families side by side, indexed by finite types.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Pair

/-!
# Values of two families side by side

For families indexed by finite types, the value of the family made of one in each half is the
tensor product of the values, independently of numberings and compatibly with bijections of the
indices and with splittings and forgettings on either side.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.IsBeside`: one family in each half.
* `HalfPlane.besideValue`: the comparison.
* `HalfPlane.wholeAt`: the value at a numbered whole disc.

## Main results

* `HalfPlane.besideValue_eq`: it can be computed at any numberings.
* `HalfPlane.besideValueAt_reindex`, `besideValue_fuse_left`, `besideValue_fuse_right`,
  `besideValue_unit_left`, `besideValue_unit_right`, `besideValue_natural`,
  `besideValue_transport`: the compatibilities.
* `HalfPlane.besideValue_whole`: at two whole discs it is the splitting of one.
-/

open CategoryTheory Limits MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u

variable {K K₀ K₁ : Type} [TopologicalSpace K] [DiscreteTopology K] [Finite K]
  [TopologicalSpace K₀] [DiscreteTopology K₀] [Finite K₀] [TopologicalSpace K₁]
  [DiscreteTopology K₁] [Finite K₁]

/-- A family is made of one family in the left half and one in the right. -/
structure IsBeside (u : K₀ ⊕ K₁ ≃ K) (e : Emb K) (e₀ : Emb K₀) (e₁ : Emb K₁) : Prop where
  left : ∀ i z, e.1 (u (Sum.inl i), z) = halves.1 (0, toDisc (e₀.1 (i, z)))
  right : ∀ j z, e.1 (u (Sum.inr j), z) = halves.1 (Fin.succ 0, toDisc (e₁.1 (j, z)))

variable {n₀ n₁ : ℕ}

/-- The right disc, numbered first. -/
theorem halvesBack_zero (z : PlaneDisc) : halvesBack.1 (0, z) = halves.1 (Fin.succ 0, z) :=
  congrArg (fun e : Emb (Fin 2) => e.1 (0, z)) (relabel_precomp_eq_select (swapFirst 0) halves)

/-- The left disc, numbered second. -/
theorem halvesBack_succ (z : PlaneDisc) : halvesBack.1 (Fin.succ 0, z) = halves.1 (0, z) :=
  congrArg (fun e : Emb (Fin 2) => e.1 (Fin.succ 0, z))
    (relabel_precomp_eq_select (swapFirst 0) halves)

/-- A numbering of both sides from one of each. -/
def besideNumbering (u : K₀ ⊕ K₁ ≃ K) (q₀ : Fin n₀ ≃ K₀) (q₁ : Fin n₁ ≃ K₁) :
    Fin (n₁ + n₀) ≃ K :=
  (appendEquiv n₁ n₀).symm.trans ((Equiv.sumCongr q₀ q₁).trans u)

omit [TopologicalSpace K] [DiscreteTopology K] [Finite K] [TopologicalSpace K₀]
  [DiscreteTopology K₀] [Finite K₀] [TopologicalSpace K₁] [DiscreteTopology K₁] [Finite K₁] in
/-- The left side comes first. -/
theorem besideNumbering_front (u : K₀ ⊕ K₁ ≃ K) (q₀ : Fin n₀ ≃ K₀) (q₁ : Fin n₁ ≃ K₁)
    (i : Fin n₀) : besideNumbering u q₀ q₁ (front i) = u (Sum.inl (q₀ i)) :=
  congrArg (fun s => u (Equiv.sumCongr q₀ q₁ s))
    ((appendEquiv n₁ n₀).symm_apply_eq.2 (appendEquiv_inl i).symm)

omit [TopologicalSpace K] [DiscreteTopology K] [Finite K] [TopologicalSpace K₀]
  [DiscreteTopology K₀] [Finite K₀] [TopologicalSpace K₁] [DiscreteTopology K₁] [Finite K₁] in
/-- The right side comes behind. -/
theorem besideNumbering_back (u : K₀ ⊕ K₁ ≃ K) (q₀ : Fin n₀ ≃ K₀) (q₁ : Fin n₁ ≃ K₁)
    (j : Fin n₁) : besideNumbering u q₀ q₁ (back j) = u (Sum.inr (q₁ j)) :=
  congrArg (fun s => u (Equiv.sumCongr q₀ q₁ s))
    ((appendEquiv n₁ n₀).symm_apply_eq.2 (appendEquiv_inr j).symm)

omit [Finite K] [Finite K₀] [Finite K₁] in
/-- Numbered, such a family is the one of the two numbered families. -/
theorem IsBeside.numbered_eq {u : K₀ ⊕ K₁ ≃ K} {e : Emb K} {e₀ : Emb K₀} {e₁ : Emb K₁}
    (h : IsBeside u e e₀ e₁) (q₀ : Fin n₀ ≃ K₀) (q₁ : Fin n₁ ≃ K₁) :
    numbered (besideNumbering u q₀ q₁) e =
      trailMap (rightHalf n₁ (numbered q₁ e₁)) n₀ (numbered q₀ e₀) :=
  appendEmb_ext
    (fun i z => (congrArg (fun x => e.1 (x, z)) (besideNumbering_front u q₀ q₁ i)).trans
      ((h.left (q₀ i) z).trans ((halvesBack_succ _).symm.trans
        (rightHalf_zero (numbered q₁ e₁) (toDisc (e₀.1 (q₀ i, z)))).symm)))
    (fun j z => (congrArg (fun x => e.1 (x, z)) (besideNumbering_back u q₀ q₁ j)).trans
      ((h.right (q₁ j) z).trans ((halvesBack_zero _).symm.trans
        (rightHalf_succ (numbered q₁ e₁) j z).symm)))

variable {A : Type u}

omit [TopologicalSpace K] [DiscreteTopology K] [Finite K] [TopologicalSpace K₀]
  [DiscreteTopology K₀] [Finite K₀] [TopologicalSpace K₁] [DiscreteTopology K₁] [Finite K₁] in
/-- The labels numbered with the left side first. -/
theorem comp_besideNumbering (u : K₀ ⊕ K₁ ≃ K) (q₀ : Fin n₀ ≃ K₀) (q₁ : Fin n₁ ≃ K₁)
    {X : K → A} {X₀ : K₀ → A} {X₁ : K₁ → A} (h₀ : ∀ i, X (u (Sum.inl i)) = X₀ i)
    (h₁ : ∀ j, X (u (Sum.inr j)) = X₁ j) :
    X ∘ besideNumbering u q₀ q₁ = append (X₀ ∘ q₀) (X₁ ∘ q₁) :=
  funext (forall_append
    (fun i => ((congrArg X (besideNumbering_front u q₀ q₁ i)).trans (h₀ (q₀ i))).trans
      (append_front (X₀ ∘ q₀) (X₁ ∘ q₁) i).symm)
    fun j => ((congrArg X (besideNumbering_back u q₀ q₁ j)).trans (h₁ (q₁ j))).trans
      (append_back (X₀ ∘ q₀) (X₁ ∘ q₁) j).symm)

variable {k : Type w} [CommRing k] [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  (σ : DiscCocone k A A orientation) (ψ : σ.oneDisc whole ≅ 𝟭 A)

omit [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
/-- An operation at numberings, between numbered families. -/
theorem atNumbering_opAt {n m a b : ℕ} (O : NaturalOp σ n m) (q' : Fin n ≃ Fin a)
    (q : Fin m ≃ Fin b) (Q' : Fin a ≃ K₀) (Q : Fin b ≃ K) {e : Emb K} {e' : Emb K₀}
    {X : K → A} {X' : K₀ → A}
    (he : numbered (q'.trans Q') e' = O.config.precomp (numbered (q.trans Q) e))
    (hX : O.label.obj (X' ∘ q'.trans Q') = X ∘ q.trans Q) :
    atNumbering σ Q' e' X' ≪≫ opAt σ O.op (q'.trans Q') (q.trans Q) he hX =
      finOp σ O q' q (e' := numbered Q' e') (e := numbered Q e) (X' := X' ∘ Q') (X := X ∘ Q)
        he hX ≪≫ atNumbering σ Q e X := by
  have key : ∀ {n' : ℕ} {L : Type} [TopologicalSpace L] [DiscreteTopology L] [Finite L]
      (P : Fin n' ≃ L) (x : Emb L) (Z : L → A),
      atNumbering σ P x Z = atFin σ (numbered P x) (Z ∘ P) ≪≫
        reindex σ P (rfl : numbered P x = _) (rfl : Z ∘ P = _) :=
    fun {n'} {L} _ _ _ P x Z => ((atNumbering_reindex σ P (Equiv.refl (Fin n'))
      (e' := numbered P x) (X' := Z ∘ P) rfl rfl).trans (Iso.refl_trans _)).symm
  rw [key Q' e' X', key Q e X]
  unfold finOp
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]
  exact congrArg (_ ≪≫ ·) ((reindex_opAt σ O.op q' Q' (q.trans Q) rfl rfl he hX).trans
    (opAt_reindex σ O.op q' q Q he hX rfl rfl).symm)

omit [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
/-- An operation at numberings, after the value at the smaller. -/
theorem atNumbering_opAt_eq {n m : ℕ} (O : σ.Operation n m) (q' : Fin n ≃ K₀) (q : Fin m ≃ K)
    {e : Emb K} {e' : Emb K₀} {X : K → A} {X' : K₀ → A}
    (he : numbered q' e' = O.config.precomp (numbered q e)) (hX : O.label (X' ∘ q') = X ∘ q) :
    atNumbering σ q' e' X' ≪≫ opAt σ O q' q he hX =
      (σ.value.cast he rfl ≪≫ O.app (numbered q e) (X' ∘ q') ≪≫ σ.value.cast rfl hX) ≪≫
        atNumbering σ q e X := by
  simp [opAt]

/-- The comparison at equal families and labels. -/
def pairCast (f : Emb (Fin n₁)) (Y : Fin n₁ → A) (g : Emb (Fin n₀)) (X : Fin n₀ → A)
    {e : DiscEmbeddings orientation (n₁ + n₀)} {Z : Fin (n₁ + n₀) → A}
    (he : e = trailMap (rightHalf n₁ f) n₀ g) (hZ : Z = append X Y) :
    σ.value.obj e Z ≅ σ.value.obj g X ⊗ σ.value.obj f Y :=
  σ.value.cast he hZ ≪≫ pairAt σ ψ f Y g X

/-- The value at numberings of two families side by side. -/
def besideValueAt {u : K₀ ⊕ K₁ ≃ K} {e : Emb K} {e₀ : Emb K₀} {e₁ : Emb K₁}
    (h : IsBeside u e e₀ e₁) {X : K → A} {X₀ : K₀ → A} {X₁ : K₁ → A}
    (h₀ : ∀ i, X (u (Sum.inl i)) = X₀ i) (h₁ : ∀ j, X (u (Sum.inr j)) = X₁ j)
    (q₀ : Fin n₀ ≃ K₀) (q₁ : Fin n₁ ≃ K₁) :
    valueObj σ e X ≅ valueObj σ e₀ X₀ ⊗ valueObj σ e₁ X₁ :=
  (atNumbering σ (besideNumbering u q₀ q₁) e X).symm ≪≫
    pairCast σ ψ _ _ _ _ (h.numbered_eq q₀ q₁) (comp_besideNumbering u q₀ q₁ h₀ h₁) ≪≫
    (atNumbering σ q₀ e₀ X₀ ⊗ᵢ atNumbering σ q₁ e₁ X₁)

/-- The value of two families side by side is the product of their values. -/
def besideValue {u : K₀ ⊕ K₁ ≃ K} {e : Emb K} {e₀ : Emb K₀} {e₁ : Emb K₁}
    (h : IsBeside u e e₀ e₁) {X : K → A} {X₀ : K₀ → A} {X₁ : K₁ → A}
    (h₀ : ∀ i, X (u (Sum.inl i)) = X₀ i) (h₁ : ∀ j, X (u (Sum.inr j)) = X₁ j) :
    valueObj σ e X ≅ valueObj σ e₀ X₀ ⊗ valueObj σ e₁ X₁ :=
  besideValueAt σ ψ h h₀ h₁ (numbering K₀) (numbering K₁)

/-- Renumbering both families. -/
theorem pairCast_renumber {m₀ m₁ : ℕ} (τ₀ : Fin m₀ ≃ Fin n₀) (τ₁ : Fin m₁ ≃ Fin n₁)
    (π : Fin (m₁ + m₀) ≃ Fin (n₁ + n₀)) (hπ₀ : ∀ i, π (front i) = front (τ₀ i))
    (hπ₁ : ∀ j, π (back j) = back (τ₁ j))
    {f : Emb (Fin n₁)} {Y : Fin n₁ → A} {g : Emb (Fin n₀)} {X : Fin n₀ → A}
    {f' : Emb (Fin m₁)} {Y' : Fin m₁ → A} {g' : Emb (Fin m₀)} {X' : Fin m₀ → A}
    (hf : f' = Emb.select τ₁ τ₁.injective f) (hY : Y' = Y ∘ τ₁)
    (hg : g' = Emb.select τ₀ τ₀.injective g) (hX : X' = X ∘ τ₀)
    {e : DiscEmbeddings orientation (n₁ + n₀)} {Z : Fin (n₁ + n₀) → A}
    {e' : DiscEmbeddings orientation (m₁ + m₀)} {Z' : Fin (m₁ + m₀) → A}
    (he : e = trailMap (rightHalf n₁ f) n₀ g) (hZ : Z = append X Y)
    (he' : e' = trailMap (rightHalf m₁ f') m₀ g') (hZ' : Z' = append X' Y')
    (hπ : e' = Emb.select π π.injective e) (hπZ : Z' = Z ∘ π) :
    renumber σ π hπ hπZ ≪≫ pairCast σ ψ f Y g X he hZ =
      pairCast σ ψ f' Y' g' X' he' hZ' ≪≫ (renumber σ τ₀ hg hX ⊗ᵢ renumber σ τ₁ hf hY) := by
  obtain rfl : m₀ = n₀ := Fin.equiv_iff_eq.1 ⟨τ₀⟩
  obtain rfl : m₁ = n₁ := Fin.equiv_iff_eq.1 ⟨τ₁⟩
  subst he hZ he' hZ'
  obtain rfl : g' = (DiscConfiguration.relabel τ₀).precomp g :=
    hg.trans (relabel_precomp_eq_select τ₀ g).symm
  subst hX hY
  obtain rfl : π = appendPerm τ₀ * behindPerm τ₁ m₀ :=
    Equiv.ext (forall_append
      (fun i => (hπ₀ i).trans ((appendPerm_front τ₀ i).symm.trans
        (congrArg (appendPerm τ₀) (behindPerm_front τ₁ i).symm)))
      fun j => (hπ₁ j).trans ((appendPerm_back τ₀ (τ₁ j)).symm.trans
        (congrArg (appendPerm τ₀) (behindPerm_back τ₁ j).symm)))
  have hf' : f' = (DiscConfiguration.relabel τ₁).precomp f :=
    hf.trans (relabel_precomp_eq_select τ₁ f).symm
  have heB : appendEmb m₁ m₀ (rightHalf m₁ f', (DiscConfiguration.relabel τ₀).precomp g) =
      (DiscConfiguration.relabel (behindPerm τ₁ m₀)).precomp
        (appendEmb m₁ m₀ (rightHalf m₁ f, (DiscConfiguration.relabel τ₀).precomp g)) :=
    (congrArg (fun x => appendEmb m₁ m₀ (x, (DiscConfiguration.relabel τ₀).precomp g))
      ((congrArg (rightHalf m₁) hf').trans (rightHalf_relabel τ₁ f))).trans
      (appendEmb_behind τ₁ _ _)
  have hXB : append (X ∘ τ₀) (Y ∘ τ₁) = append (X ∘ τ₀) Y ∘ behindPerm τ₁ m₀ :=
    append_behindPerm τ₁ (X ∘ τ₀) Y
  have h₁ := pairAt_move_behind σ ψ τ₁ hf' rfl ((DiscConfiguration.relabel τ₀).precomp g)
    (X ∘ τ₀) heB hXB
  have h₂ := pairAt_move σ ψ f Y τ₀ g X
  have hm : renumber σ (appendPerm τ₀ * behindPerm τ₁ m₀) hπ hπZ =
      σ.move (behindPerm τ₁ m₀) heB hXB ≪≫ trailRelabelAt σ (rightHalf m₁ f) Y τ₀ g X :=
    (σ.move_trans _ _ _ _ _ _).symm
  have key : ∀ {a b d d₀ x x₀ y y₀ : A} (B : a ≅ b) (R : b ≅ d) (P : d ≅ x ⊗ y)
      (P₁ : b ≅ x₀ ⊗ y) (P₀ : a ≅ x₀ ⊗ y₀) (M₁ : y₀ ≅ y) (M₀ : x₀ ≅ x)
      (M₁' : y₀ ≅ y) (M₀' : x₀ ≅ x),
      B ≪≫ P₁ = P₀ ≪≫ whiskerLeftIso x₀ M₁ → R ≪≫ P = P₁ ≪≫ whiskerRightIso M₀ y →
      M₁' = M₁ → M₀' = M₀ →
      (B ≪≫ R) ≪≫ Iso.refl d ≪≫ P = (Iso.refl a ≪≫ P₀) ≪≫ (M₀' ⊗ᵢ M₁') := by
    intro a b d d₀ x x₀ y y₀ B R P P₁ P₀ M₁ M₀ M₁' M₀' hB hR e₁ e₀
    subst e₁ e₀
    refine Iso.ext ?_
    have hB' := congrArg Iso.hom hB
    have hR' := congrArg Iso.hom hR
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hB' hR'
    simp only [Iso.trans_hom, Iso.refl_hom, Category.id_comp, tensorIso_hom, Category.assoc]
    rw [hR', reassoc_of% hB', tensorHom_def']
  exact (congrArg (· ≪≫ _) hm).trans (key (d₀ := 𝟙_ A) _ _ _ _ _ _ _ _ _ h₁ h₂ rfl rfl)

section Reindex

variable {L L₀ L₁ : Type} [TopologicalSpace L] [DiscreteTopology L] [Finite L]
  [TopologicalSpace L₀] [DiscreteTopology L₀] [Finite L₀] [TopologicalSpace L₁]
  [DiscreteTopology L₁] [Finite L₁] {m₀ m₁ : ℕ}
  {u : K₀ ⊕ K₁ ≃ K} {u' : L₀ ⊕ L₁ ≃ L} {e : Emb K} {e₀ : Emb K₀} {e₁ : Emb K₁}
  {e' : Emb L} {e₀' : Emb L₀} {e₁' : Emb L₁} {X : K → A} {X₀ : K₀ → A} {X₁ : K₁ → A}
  {X' : L → A} {X₀' : L₀ → A} {X₁' : L₁ → A}
  (h : IsBeside u e e₀ e₁) (h₀ : ∀ i, X (u (Sum.inl i)) = X₀ i)
  (h₁ : ∀ j, X (u (Sum.inr j)) = X₁ j)
  (h' : IsBeside u' e' e₀' e₁') (h₀' : ∀ i, X' (u' (Sum.inl i)) = X₀' i)
  (h₁' : ∀ j, X' (u' (Sum.inr j)) = X₁' j)

/-- Bijections of the indices, at any numberings. -/
theorem besideValueAt_reindex (v : L ≃ K) (v₀ : L₀ ≃ K₀) (v₁ : L₁ ≃ K₁)
    (hv₀ : ∀ i, v (u' (Sum.inl i)) = u (Sum.inl (v₀ i)))
    (hv₁ : ∀ j, v (u' (Sum.inr j)) = u (Sum.inr (v₁ j)))
    (he : e' = Emb.select v v.injective e) (hX : X' = X ∘ v)
    (he₀ : e₀' = Emb.select v₀ v₀.injective e₀) (hX₀ : X₀' = X₀ ∘ v₀)
    (he₁ : e₁' = Emb.select v₁ v₁.injective e₁) (hX₁ : X₁' = X₁ ∘ v₁)
    (q₀ : Fin n₀ ≃ K₀) (q₁ : Fin n₁ ≃ K₁) (q₀' : Fin m₀ ≃ L₀) (q₁' : Fin m₁ ≃ L₁) :
    reindex σ v he hX ≪≫ besideValueAt σ ψ h h₀ h₁ q₀ q₁ =
      besideValueAt σ ψ h' h₀' h₁' q₀' q₁' ≪≫
        (reindex σ v₀ he₀ hX₀ ⊗ᵢ reindex σ v₁ he₁ hX₁) := by
  subst he hX he₀ hX₀ he₁ hX₁
  have hsq : ∀ {a b : ℕ} {M M' : Type} [TopologicalSpace M] [DiscreteTopology M] [Finite M]
      [TopologicalSpace M'] [DiscreteTopology M'] [Finite M'] (w : M' ≃ M) (Q : Fin a ≃ M)
      (Q' : Fin b ≃ M') (x : Emb M) (Z : M → A),
      atNumbering σ Q' (Emb.select w w.injective x) (Z ∘ w) ≪≫ reindex σ w rfl rfl =
        renumber σ ((Q'.trans w).trans Q.symm)
          (e' := numbered Q' (Emb.select w w.injective x)) (X' := (Z ∘ w) ∘ Q')
          (e := numbered Q x) (X := Z ∘ Q)
          (Emb.ext' fun i z => congrArg (fun p => x.1 (p, z)) (Q.apply_symm_apply _).symm)
          (funext fun i => congrArg Z (Q.apply_symm_apply _).symm) ≪≫ atNumbering σ Q x Z := by
    intro a b M M' _ _ _ _ _ _ w Q Q' x Z
    refine (atNumbering_reindex σ w Q' rfl rfl).trans ((Iso.refl_trans _).trans ?_)
    exact ((renumber_trans σ _ _ _ _ _ _).trans (renumber_congr σ (Equiv.ext fun i => by
      simp) _ _)).symm
  have hπ₀ : ∀ i, ((besideNumbering u' q₀' q₁').trans v).trans (besideNumbering u q₀ q₁).symm
      (front i) = front ((q₀'.trans v₀).trans q₀.symm i) := fun i => by
    refine (Equiv.trans_apply _ _ _).trans ((Equiv.symm_apply_eq _).2 ?_)
    simp [besideNumbering_front, hv₀]
  have hπ₁ : ∀ j, ((besideNumbering u' q₀' q₁').trans v).trans (besideNumbering u q₀ q₁).symm
      (back j) = back ((q₁'.trans v₁).trans q₁.symm j) := fun j => by
    refine (Equiv.trans_apply _ _ _).trans ((Equiv.symm_apply_eq _).2 ?_)
    simp [besideNumbering_back, hv₁]
  have key : ∀ {a a' b b' x x' y y' x₁ x₁' y₁ y₁' : A} (αK : b ≅ a) (αL : b' ≅ a') (R : a' ≅ a)
      (π : b' ≅ b) (P : b ≅ x ⊗ y) (P' : b' ≅ x' ⊗ y') (r₀ : x' ≅ x) (r₁ : y' ≅ y)
      (β₀ : x ≅ x₁) (β₁ : y ≅ y₁) (β₀' : x' ≅ x₁') (β₁' : y' ≅ y₁') (R₀ : x₁' ≅ x₁)
      (R₁ : y₁' ≅ y₁), αL ≪≫ R = π ≪≫ αK → π ≪≫ P = P' ≪≫ (r₀ ⊗ᵢ r₁) →
      β₀' ≪≫ R₀ = r₀ ≪≫ β₀ → β₁' ≪≫ R₁ = r₁ ≪≫ β₁ →
      R ≪≫ αK.symm ≪≫ P ≪≫ (β₀ ⊗ᵢ β₁) =
        (αL.symm ≪≫ P' ≪≫ (β₀' ⊗ᵢ β₁')) ≪≫ (R₀ ⊗ᵢ R₁) := by
    intro a a' b b' x x' y y' x₁ x₁' y₁ y₁' αK αL R π P P' r₀ r₁ β₀ β₁ β₀' β₁' R₀ R₁ ha hP hb hc
    refine Iso.ext ?_
    have ha' := congrArg Iso.hom ha
    have hP' := congrArg Iso.hom hP
    have hb' := congrArg Iso.hom hb
    have hc' := congrArg Iso.hom hc
    simp only [Iso.trans_hom, tensorIso_hom] at ha' hP' hb' hc'
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Category.assoc, tensorHom_comp_tensorHom]
    rw [hb', hc', ← tensorHom_comp_tensorHom, ← reassoc_of% hP',
      ← Iso.inv_comp_eq αL |>.2 ha'.symm]
    simp
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hsq v _ _ e X)
    (pairCast_renumber σ ψ _ _ _ hπ₀ hπ₁ _ _ _ _ _ _ _ _ _ _)
    (hsq v₀ q₀ q₀' e₀ X₀) (hsq v₁ q₁ q₁' e₁ X₁)

end Reindex

/-- It can be computed at any numberings. -/
theorem besideValue_eq {u : K₀ ⊕ K₁ ≃ K} {e : Emb K} {e₀ : Emb K₀} {e₁ : Emb K₁}
    (h : IsBeside u e e₀ e₁) {X : K → A} {X₀ : K₀ → A} {X₁ : K₁ → A}
    (h₀ : ∀ i, X (u (Sum.inl i)) = X₀ i) (h₁ : ∀ j, X (u (Sum.inr j)) = X₁ j)
    (q₀ : Fin n₀ ≃ K₀) (q₁ : Fin n₁ ≃ K₁) :
    besideValue σ ψ h h₀ h₁ = besideValueAt σ ψ h h₀ h₁ q₀ q₁ := by
  have h' := besideValueAt_reindex σ ψ h h₀ h₁ h h₀ h₁ (Equiv.refl K) (Equiv.refl K₀)
    (Equiv.refl K₁) (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl rfl rfl
    (numbering K₀) (numbering K₁) q₀ q₁
  refine (Iso.refl_trans _).symm.trans ((congrArg (· ≪≫ _) (reindex_refl σ _ _).symm).trans
    (h'.trans ((congrArg (_ ≪≫ ·) (congrArg₂ tensorIso (reindex_refl σ _ _)
      (reindex_refl σ _ _))).trans (Iso.ext ?_))))
  simp

section Operations

variable {L L₀ L₁ : Type} [TopologicalSpace L] [DiscreteTopology L] [Finite L]
  [TopologicalSpace L₀] [DiscreteTopology L₀] [Finite L₀] [TopologicalSpace L₁]
  [DiscreteTopology L₁] [Finite L₁] {s : ℕ}
  {u : K₀ ⊕ K₁ ≃ K} {u' : L₀ ⊕ L₁ ≃ L} {e : Emb K} {e₀ : Emb K₀} {e₁ : Emb K₁}
  {e' : Emb L} {e₀' : Emb L₀} {e₁' : Emb L₁} {X : K → A} {X₀ : K₀ → A} {X₁ : K₁ → A}
  {X' : L → A} {X₀' : L₀ → A} {X₁' : L₁ → A}
  (h : IsBeside u e e₀ e₁) (h₀ : ∀ i, X (u (Sum.inl i)) = X₀ i)
  (h₁ : ∀ j, X (u (Sum.inr j)) = X₁ j)
  (h' : IsBeside u' e' e₀' e₁') (h₀' : ∀ i, X' (u' (Sum.inl i)) = X₀' i)
  (h₁' : ∀ j, X' (u' (Sum.inr j)) = X₁' j)

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
/-- The comparisons pass an operation if the numbered ones do. -/
theorem beside_comm {a a' b b' x x' y y' x₁ x₁' y₁ y₁' : A} (αK : b ≅ a) (αL : b' ≅ a')
    (O : a' ≅ a) (π : b' ≅ b) (P : b ≅ x ⊗ y) (P' : b' ≅ x' ⊗ y') (r₀ : x' ≅ x) (r₁ : y' ≅ y)
    (β₀ : x ≅ x₁) (β₁ : y ≅ y₁) (β₀' : x' ≅ x₁') (β₁' : y' ≅ y₁') (R₀ : x₁' ≅ x₁)
    (R₁ : y₁' ≅ y₁) (ha : αL ≪≫ O = π ≪≫ αK) (hP : π ≪≫ P = P' ≪≫ (r₀ ⊗ᵢ r₁))
    (hb : β₀' ≪≫ R₀ = r₀ ≪≫ β₀) (hc : β₁' ≪≫ R₁ = r₁ ≪≫ β₁) :
    O ≪≫ αK.symm ≪≫ P ≪≫ (β₀ ⊗ᵢ β₁) =
      (αL.symm ≪≫ P' ≪≫ (β₀' ⊗ᵢ β₁')) ≪≫ (R₀ ⊗ᵢ R₁) := by
  refine Iso.ext ?_
  have ha' := congrArg Iso.hom ha
  have hP' := congrArg Iso.hom hP
  have hb' := congrArg Iso.hom hb
  have hc' := congrArg Iso.hom hc
  simp only [Iso.trans_hom, tensorIso_hom] at ha' hP' hb' hc'
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Category.assoc, tensorHom_comp_tensorHom]
  rw [hb', hc', ← tensorHom_comp_tensorHom, ← reassoc_of% hP',
    ← Iso.inv_comp_eq αL |>.2 ha'.symm]
  simp

/-- A splitting in the left half. -/
theorem pairCast_fuse {f : Emb (Fin n₁)} {f' : Emb (Fin n₁)} {Y Y' : Fin n₁ → A}
    {g : DiscEmbeddings orientation (s + 1)} {g' : DiscEmbeddings orientation (s + 2)}
    {W : Fin (s + 1) → A} {W' : Fin (s + 2) → A} (hf : f' = f) (hY : Y' = Y)
    (hg : g' = (DiscConfiguration.pair s).precomp g) (hW : (DiscTuple.merge A s).obj W' = W)
    {x : DiscEmbeddings orientation (n₁ + (s + 1))}
    {x' : DiscEmbeddings orientation (n₁ + (s + 2))}
    {Z : Fin (n₁ + (s + 1)) → A} {Z' : Fin (n₁ + (s + 2)) → A}
    (hx : x = trailMap (rightHalf n₁ f) (s + 1) g) (hZ : Z = append W Y)
    (hx' : x' = trailMap (rightHalf n₁ f') (s + 2) g') (hZ' : Z' = append W' Y')
    (hop : numbered (Equiv.refl (Fin (n₁ + s + 2))) x' = (DiscConfiguration.pair (n₁ + s)).precomp
      (numbered (Equiv.refl (Fin (n₁ + s + 1))) x))
    (hopX : (DiscTuple.merge A (n₁ + s)).obj (Z' ∘ Equiv.refl (Fin (n₁ + s + 2))) =
      Z ∘ Equiv.refl (Fin (n₁ + s + 1))) :
    finOp σ (fuseOp σ (n₁ + s)) (Equiv.refl _) (Equiv.refl _) hop hopX ≪≫
        pairCast σ ψ f Y g W hx hZ =
      pairCast σ ψ f' Y' g' W' hx' hZ' ≪≫
        ((σ.value.cast hg rfl ≪≫ DiscValue.fuseAt σ.fuse g W' ≪≫ σ.value.cast rfl hW) ⊗ᵢ
          σ.value.cast hf hY) := by
  subst hf hY hg hW hx hZ hx' hZ'
  have hp := pairAt_fuse σ ψ f' Y' g W'
  have hq := trailFuseAt_eq_finOp σ (rightHalf n₁ f') Y' g W'
  have key : ∀ {b b' x x' y : A} (T T' : b' ≅ b) (P : b ≅ x ⊗ y) (P' : b' ≅ x' ⊗ y) (F : x' ≅ x),
      T ≪≫ P = P' ≪≫ whiskerRightIso F y → T = T' →
      T' ≪≫ Iso.refl b ≪≫ P =
        (Iso.refl b' ≪≫ P') ≪≫ ((Iso.refl x' ≪≫ F ≪≫ Iso.refl x) ⊗ᵢ Iso.refl y) := by
    intro b b' x x' y T T' P P' F hTP e
    subst e
    exact Iso.ext (by simpa using congrArg Iso.hom hTP)
  exact key _ _ _ _ _ hp hq

/-- A forgetting in the left half. -/
theorem pairCast_unit {f : Emb (Fin n₁)} {f' : Emb (Fin n₁)} {Y Y' : Fin n₁ → A}
    {g : DiscEmbeddings orientation (s + 1)} {g' : DiscEmbeddings orientation s}
    {W : Fin (s + 1) → A} {W' : Fin s → A} (hf : f' = f) (hY : Y' = Y)
    (hg : g' = (DiscConfiguration.drop s).precomp g) (hW : (DiscTuple.addUnit A s).obj W' = W)
    {x : DiscEmbeddings orientation (n₁ + (s + 1))}
    {x' : DiscEmbeddings orientation (n₁ + s)}
    {Z : Fin (n₁ + (s + 1)) → A} {Z' : Fin (n₁ + s) → A}
    (hx : x = trailMap (rightHalf n₁ f) (s + 1) g) (hZ : Z = append W Y)
    (hx' : x' = trailMap (rightHalf n₁ f') s g') (hZ' : Z' = append W' Y')
    (hop : numbered (Equiv.refl (Fin (n₁ + s))) x' = (DiscConfiguration.drop (n₁ + s)).precomp
      (numbered (Equiv.refl (Fin (n₁ + s + 1))) x))
    (hopX : (DiscTuple.addUnit A (n₁ + s)).obj (Z' ∘ Equiv.refl (Fin (n₁ + s))) =
      Z ∘ Equiv.refl (Fin (n₁ + s + 1))) :
    finOp σ (unitOp σ (n₁ + s)) (Equiv.refl _) (Equiv.refl _) hop hopX ≪≫
        pairCast σ ψ f Y g W hx hZ =
      pairCast σ ψ f' Y' g' W' hx' hZ' ≪≫
        ((σ.value.cast hg rfl ≪≫ DiscValue.unitAt σ.unit g W' ≪≫ σ.value.cast rfl hW) ⊗ᵢ
          σ.value.cast hf hY) := by
  subst hf hY hg hW hx hZ hx' hZ'
  have hp := pairAt_unit σ ψ f' Y' g W'
  have hq := trailUnitAt_eq_finOp σ (rightHalf n₁ f') Y' g W'
  have key : ∀ {b b' x x' y : A} (T T' : b' ≅ b) (P : b ≅ x ⊗ y) (P' : b' ≅ x' ⊗ y) (F : x' ≅ x),
      T ≪≫ P = P' ≪≫ whiskerRightIso F y → T = T' →
      T' ≪≫ Iso.refl b ≪≫ P =
        (Iso.refl b' ≪≫ P') ≪≫ ((Iso.refl x' ≪≫ F ≪≫ Iso.refl x) ⊗ᵢ Iso.refl y) := by
    intro b b' x x' y T T' P P' F hTP e
    subst e
    exact Iso.ext (by simpa using congrArg Iso.hom hTP)
  exact key _ _ _ _ _ hp hq

/-- A splitting in the right half. -/
theorem pairCast_fuse_behind {f : DiscEmbeddings orientation (s + 1)}
    {f' : DiscEmbeddings orientation (s + 2)} {Y : Fin (s + 1) → A} {Y' : Fin (s + 2) → A}
    {g g' : Emb (Fin n₀)} {W W' : Fin n₀ → A} (hg : g' = g) (hW : W' = W)
    (hf : f' = (DiscConfiguration.pair s).precomp f) (hY : (DiscTuple.merge A s).obj Y' = Y)
    {x : DiscEmbeddings orientation (s + 1 + n₀)}
    {x' : DiscEmbeddings orientation (s + 2 + n₀)}
    {Z : Fin (s + 1 + n₀) → A} {Z' : Fin (s + 2 + n₀) → A}
    (hx : x = trailMap (rightHalf (s + 1) f) n₀ g) (hZ : Z = append W Y)
    (hx' : x' = trailMap (rightHalf (s + 2) f') n₀ g') (hZ' : Z' = append W' Y')
    (hop : numbered (backTwo s n₀) x' =
      (DiscConfiguration.pair (s + n₀)).precomp (numbered (backFirst s n₀) x))
    (hopX : (DiscTuple.merge A (s + n₀)).obj (Z' ∘ backTwo s n₀) = Z ∘ backFirst s n₀) :
    finOp σ (fuseOp σ (s + n₀)) (backTwo s n₀) (backFirst s n₀) hop hopX ≪≫
        pairCast σ ψ f Y g W hx hZ =
      pairCast σ ψ f' Y' g' W' hx' hZ' ≪≫
        (σ.value.cast hg hW ⊗ᵢ
          (σ.value.cast hf rfl ≪≫ DiscValue.fuseAt σ.fuse f Y' ≪≫ σ.value.cast rfl hY)) := by
  subst hg hW hf hY hx hZ hx' hZ'
  have hp := pairAt_fuse_behind σ ψ f Y' g' W' hop hopX
  have key : ∀ {b b' x y y' : A} (T : b' ≅ b) (P : b ≅ x ⊗ y) (P' : b' ≅ x ⊗ y') (F : y' ≅ y),
      T ≪≫ P = P' ≪≫ whiskerLeftIso x F →
      T ≪≫ Iso.refl b ≪≫ P =
        (Iso.refl b' ≪≫ P') ≪≫ (Iso.refl x ⊗ᵢ (Iso.refl y' ≪≫ F ≪≫ Iso.refl y)) := by
    intro b b' x y y' T P P' F hTP
    exact Iso.ext (by simpa using congrArg Iso.hom hTP)
  exact key _ _ _ _ hp

/-- A forgetting in the right half. -/
theorem pairCast_unit_behind {f : DiscEmbeddings orientation (s + 1)}
    {f' : DiscEmbeddings orientation s} {Y : Fin (s + 1) → A} {Y' : Fin s → A}
    {g g' : Emb (Fin n₀)} {W W' : Fin n₀ → A} (hg : g' = g) (hW : W' = W)
    (hf : f' = (DiscConfiguration.drop s).precomp f) (hY : (DiscTuple.addUnit A s).obj Y' = Y)
    {x : DiscEmbeddings orientation (s + 1 + n₀)} {x' : DiscEmbeddings orientation (s + n₀)}
    {Z : Fin (s + 1 + n₀) → A} {Z' : Fin (s + n₀) → A}
    (hx : x = trailMap (rightHalf (s + 1) f) n₀ g) (hZ : Z = append W Y)
    (hx' : x' = trailMap (rightHalf s f') n₀ g') (hZ' : Z' = append W' Y')
    (hop : numbered (Equiv.refl (Fin (s + n₀))) x' =
      (DiscConfiguration.drop (s + n₀)).precomp (numbered (backFirst s n₀) x))
    (hopX : (DiscTuple.addUnit A (s + n₀)).obj (Z' ∘ Equiv.refl (Fin (s + n₀))) =
      Z ∘ backFirst s n₀) :
    finOp σ (unitOp σ (s + n₀)) (Equiv.refl _) (backFirst s n₀) hop hopX ≪≫
        pairCast σ ψ f Y g W hx hZ =
      pairCast σ ψ f' Y' g' W' hx' hZ' ≪≫
        (σ.value.cast hg hW ⊗ᵢ
          (σ.value.cast hf rfl ≪≫ DiscValue.unitAt σ.unit f Y' ≪≫ σ.value.cast rfl hY)) := by
  subst hg hW hf hY hx hZ hx' hZ'
  have hp := pairAt_unit_behind σ ψ f Y' g' W' hop hopX
  have key : ∀ {b b' x y y' : A} (T : b' ≅ b) (P : b ≅ x ⊗ y) (P' : b' ≅ x ⊗ y') (F : y' ≅ y),
      T ≪≫ P = P' ≪≫ whiskerLeftIso x F →
      T ≪≫ Iso.refl b ≪≫ P =
        (Iso.refl b' ≪≫ P') ≪≫ (Iso.refl x ⊗ᵢ (Iso.refl y' ≪≫ F ≪≫ Iso.refl y)) := by
    intro b b' x y y' T P P' F hTP
    exact Iso.ext (by simpa using congrArg Iso.hom hTP)
  exact key _ _ _ _ hp

/-- A splitting on the left, the right side renumbered. -/
theorem besideValue_fuse_left (p₀' : Fin (s + 2) ≃ L₀) (p₀ : Fin (s + 1) ≃ K₀)
    (q₁' : Fin n₁ ≃ L₁) (v₁ : L₁ ≃ K₁)
    (he₀ : numbered p₀' e₀' = (DiscConfiguration.pair s).precomp (numbered p₀ e₀))
    (hX₀ : (DiscTuple.merge A s).obj (X₀' ∘ p₀') = X₀ ∘ p₀)
    (he₁ : e₁' = Emb.select v₁ v₁.injective e₁) (hX₁ : X₁' = X₁ ∘ v₁)
    (he : numbered (besideNumbering (n₀ := s + 2) u' p₀' q₁') e' = (DiscConfiguration.pair (n₁ + s)).precomp
      (numbered (besideNumbering (n₀ := s + 1) u p₀ (q₁'.trans v₁)) e))
    (hX : (DiscTuple.merge A (n₁ + s)).obj (X' ∘ besideNumbering (n₀ := s + 2) u' p₀' q₁') =
      X ∘ besideNumbering (n₀ := s + 1) u p₀ (q₁'.trans v₁)) :
    opAt σ (fuseOp σ (n₁ + s)).op (besideNumbering (n₀ := s + 2) u' p₀' q₁')
        (besideNumbering (n₀ := s + 1) u p₀ (q₁'.trans v₁)) he hX ≪≫ besideValue σ ψ h h₀ h₁ =
      besideValue σ ψ h' h₀' h₁' ≪≫
        (opAt σ (fuseOp σ s).op p₀' p₀ he₀ hX₀ ⊗ᵢ reindex σ v₁ he₁ hX₁) := by
  rw [besideValue_eq σ ψ h h₀ h₁ p₀ (q₁'.trans v₁), besideValue_eq σ ψ h' h₀' h₁' p₀' q₁']
  exact beside_comm _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (atNumbering_opAt σ (fuseOp σ (n₁ + s)) (Equiv.refl _) (Equiv.refl _)
      (besideNumbering (n₀ := s + 2) u' p₀' q₁') (besideNumbering (n₀ := s + 1) u p₀ (q₁'.trans v₁))
      (e := e) (e' := e') (X := X) (X' := X') he hX)
    (pairCast_fuse σ ψ (by subst he₁; rfl) (by subst hX₁; rfl) he₀ hX₀ _ _ _ _ _ _)
    (atNumbering_opAt_eq σ (fuseOp σ s).op p₀' p₀ he₀ hX₀)
    (atNumbering_reindex σ v₁ q₁' he₁ hX₁)

/-- A forgetting on the left, the right side renumbered. -/
theorem besideValue_unit_left (p₀' : Fin s ≃ L₀) (p₀ : Fin (s + 1) ≃ K₀)
    (q₁' : Fin n₁ ≃ L₁) (v₁ : L₁ ≃ K₁)
    (he₀ : numbered p₀' e₀' = (DiscConfiguration.drop s).precomp (numbered p₀ e₀))
    (hX₀ : (DiscTuple.addUnit A s).obj (X₀' ∘ p₀') = X₀ ∘ p₀)
    (he₁ : e₁' = Emb.select v₁ v₁.injective e₁) (hX₁ : X₁' = X₁ ∘ v₁)
    (he : numbered (besideNumbering (n₀ := s) u' p₀' q₁') e' = (DiscConfiguration.drop (n₁ + s)).precomp
      (numbered (besideNumbering (n₀ := s + 1) u p₀ (q₁'.trans v₁)) e))
    (hX : (DiscTuple.addUnit A (n₁ + s)).obj (X' ∘ besideNumbering (n₀ := s) u' p₀' q₁') =
      X ∘ besideNumbering (n₀ := s + 1) u p₀ (q₁'.trans v₁)) :
    opAt σ (unitOp σ (n₁ + s)).op (besideNumbering (n₀ := s) u' p₀' q₁')
        (besideNumbering (n₀ := s + 1) u p₀ (q₁'.trans v₁)) he hX ≪≫ besideValue σ ψ h h₀ h₁ =
      besideValue σ ψ h' h₀' h₁' ≪≫
        (opAt σ (unitOp σ s).op p₀' p₀ he₀ hX₀ ⊗ᵢ reindex σ v₁ he₁ hX₁) := by
  rw [besideValue_eq σ ψ h h₀ h₁ p₀ (q₁'.trans v₁), besideValue_eq σ ψ h' h₀' h₁' p₀' q₁']
  exact beside_comm _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (atNumbering_opAt σ (unitOp σ (n₁ + s)) (Equiv.refl _) (Equiv.refl _)
      (besideNumbering (n₀ := s) u' p₀' q₁') (besideNumbering (n₀ := s + 1) u p₀ (q₁'.trans v₁))
      (e := e) (e' := e') (X := X) (X' := X') he hX)
    (pairCast_unit σ ψ (by subst he₁; rfl) (by subst hX₁; rfl) he₀ hX₀ _ _ _ _ _ _)
    (atNumbering_opAt_eq σ (unitOp σ s).op p₀' p₀ he₀ hX₀)
    (atNumbering_reindex σ v₁ q₁' he₁ hX₁)

/-- A splitting on the right, the left side renumbered. -/
theorem besideValue_fuse_right (p₁' : Fin (s + 2) ≃ L₁) (p₁ : Fin (s + 1) ≃ K₁)
    (q₀' : Fin n₀ ≃ L₀) (v₀ : L₀ ≃ K₀)
    (he₁ : numbered p₁' e₁' = (DiscConfiguration.pair s).precomp (numbered p₁ e₁))
    (hX₁ : (DiscTuple.merge A s).obj (X₁' ∘ p₁') = X₁ ∘ p₁)
    (he₀ : e₀' = Emb.select v₀ v₀.injective e₀) (hX₀ : X₀' = X₀ ∘ v₀)
    (he : numbered ((backTwo s n₀).trans (besideNumbering u' q₀' p₁')) e' =
      (DiscConfiguration.pair (s + n₀)).precomp
        (numbered ((backFirst s n₀).trans (besideNumbering u (q₀'.trans v₀) p₁)) e))
    (hX : (DiscTuple.merge A (s + n₀)).obj
        (X' ∘ (backTwo s n₀).trans (besideNumbering u' q₀' p₁')) =
      X ∘ (backFirst s n₀).trans (besideNumbering u (q₀'.trans v₀) p₁)) :
    opAt σ (fuseOp σ (s + n₀)).op ((backTwo s n₀).trans (besideNumbering u' q₀' p₁'))
        ((backFirst s n₀).trans (besideNumbering u (q₀'.trans v₀) p₁)) he hX ≪≫
          besideValue σ ψ h h₀ h₁ =
      besideValue σ ψ h' h₀' h₁' ≪≫
        (reindex σ v₀ he₀ hX₀ ⊗ᵢ opAt σ (fuseOp σ s).op p₁' p₁ he₁ hX₁) := by
  rw [besideValue_eq σ ψ h h₀ h₁ (q₀'.trans v₀) p₁, besideValue_eq σ ψ h' h₀' h₁' q₀' p₁']
  exact beside_comm _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (atNumbering_opAt σ (fuseOp σ (s + n₀)) (backTwo s n₀) (backFirst s n₀) _ _ he hX)
    (pairCast_fuse_behind σ ψ (by subst he₀; rfl) (by subst hX₀; rfl) he₁ hX₁ _ _ _ _ _ _)
    (atNumbering_reindex σ v₀ q₀' he₀ hX₀)
    (atNumbering_opAt_eq σ (fuseOp σ s).op p₁' p₁ he₁ hX₁)

/-- A forgetting on the right, the left side renumbered. -/
theorem besideValue_unit_right (p₁' : Fin s ≃ L₁) (p₁ : Fin (s + 1) ≃ K₁)
    (q₀' : Fin n₀ ≃ L₀) (v₀ : L₀ ≃ K₀)
    (he₁ : numbered p₁' e₁' = (DiscConfiguration.drop s).precomp (numbered p₁ e₁))
    (hX₁ : (DiscTuple.addUnit A s).obj (X₁' ∘ p₁') = X₁ ∘ p₁)
    (he₀ : e₀' = Emb.select v₀ v₀.injective e₀) (hX₀ : X₀' = X₀ ∘ v₀)
    (he : numbered ((Equiv.refl (Fin (s + n₀))).trans (besideNumbering u' q₀' p₁')) e' =
      (DiscConfiguration.drop (s + n₀)).precomp
        (numbered ((backFirst s n₀).trans (besideNumbering u (q₀'.trans v₀) p₁)) e))
    (hX : (DiscTuple.addUnit A (s + n₀)).obj
        (X' ∘ (Equiv.refl (Fin (s + n₀))).trans (besideNumbering u' q₀' p₁')) =
      X ∘ (backFirst s n₀).trans (besideNumbering u (q₀'.trans v₀) p₁)) :
    opAt σ (unitOp σ (s + n₀)).op ((Equiv.refl _).trans (besideNumbering u' q₀' p₁'))
        ((backFirst s n₀).trans (besideNumbering u (q₀'.trans v₀) p₁)) he hX ≪≫
          besideValue σ ψ h h₀ h₁ =
      besideValue σ ψ h' h₀' h₁' ≪≫
        (reindex σ v₀ he₀ hX₀ ⊗ᵢ opAt σ (unitOp σ s).op p₁' p₁ he₁ hX₁) := by
  rw [besideValue_eq σ ψ h h₀ h₁ (q₀'.trans v₀) p₁, besideValue_eq σ ψ h' h₀' h₁' q₀' p₁']
  exact beside_comm _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (atNumbering_opAt σ (unitOp σ (s + n₀)) (Equiv.refl _) (backFirst s n₀) _ _ he hX)
    (pairCast_unit_behind σ ψ (by subst he₀; rfl) (by subst hX₀; rfl) he₁ hX₁ _ _ _ _ _ _)
    (atNumbering_reindex σ v₀ q₀' he₀ hX₀)
    (atNumbering_opAt_eq σ (unitOp σ s).op p₁' p₁ he₁ hX₁)

end Operations

omit [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
/-- The value at the whole disc of labels named by their only one. -/
theorem wholeIso_unitTuple (y : A) :
    wholeIso σ ψ (unitTuple y) = ψ.app y ≪≫ eqToIso (unitTuple_zero y).symm := by
  have key : ∀ (y' : A) (hy : y' = y) (h : unitTuple y = unitTuple y'),
      σ.value.cast (rfl : whole = _) h ≪≫ ψ.app y' = ψ.app y ≪≫ eqToIso hy.symm := by
    rintro y' rfl h
    exact (Iso.refl_trans _).trans (Iso.trans_refl _).symm
  exact key _ (unitTuple_zero y) _

/-- Two whole discs side by side are the splitting of one. -/
theorem pairAt_whole (X Y : Fin 1 → A)
    (h : trailMap (rightHalf 1 whole) 1 whole = (DiscConfiguration.pair 0).precomp whole) :
    pairAt σ ψ whole Y whole X =
      σ.value.cast h rfl ≪≫ DiscValue.fuseAt σ.fuse whole (append (m := 1) (n := 1) X Y) ≪≫
        wholeIso σ ψ ((DiscTuple.merge A 0).obj (append (m := 1) (n := 1) X Y)) ≪≫
          ((wholeIso σ ψ X).symm ⊗ᵢ (wholeIso σ ψ Y).symm) := by
  obtain ⟨a, rfl⟩ : ∃ a, X = unitTuple a := ⟨_, eq_unitTuple X⟩
  obtain ⟨b, rfl⟩ : ∃ b, Y = unitTuple b := ⟨_, eq_unitTuple Y⟩
  have hswap : swapFirst 0 * slotFirst 1 = 1 :=
    Equiv.ext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  have key : ∀ {x y y' z : DiscEmbeddings orientation 2} {U V W : Fin 2 → A}
      (τ τ' : Equiv.Perm (Fin 2)) (_ : τ' * τ = 1)
      (hx : x = (DiscConfiguration.relabel τ).precomp y) (hU : U = V ∘ τ) (hyy : y = y')
      (hy : y' = (DiscConfiguration.relabel τ').precomp z) (hV : V = W ∘ τ')
      (hxz : x = z) (hUW : U = W) {B : A} (Φ : σ.value.obj z W ≅ B),
      σ.move τ hx hU ≪≫ σ.value.cast hyy rfl ≪≫ σ.move τ' hy hV ≪≫ Φ =
        σ.value.cast hxz hUW ≪≫ Φ := by
    intro x y y' z U V W τ τ' hτ hx hU hyy hy hV hxz hUW B Φ
    rw [← Iso.trans_assoc (σ.value.cast _ _), σ.cast_move, ← Iso.trans_assoc, σ.move_trans,
      σ.move_congr hτ, σ.cast_eq_move]
  have h₁ : pairAt σ ψ whole (unitTuple b) whole (unitTuple a) =
      (pairWhole σ ψ whole (unitTuple b)).app a :=
    Iso.ext (congr_app (homOfWhole_atOneDisc (pairWhole σ ψ whole (unitTuple b))) a)
  have h₂ : besideAt σ ψ (unitTuple a 0) whole (unitTuple b) =
      (besideWhole σ ψ (unitTuple a 0)).app b :=
    Iso.ext (congr_app (homOfWhole_atOneDisc (besideWhole σ ψ (unitTuple a 0))) b)
  have h₄ : trailMap (rightHalf 1 whole) 1 whole = rightHalf 1 whole :=
    appendEmb_whole (rightHalf 1 whole)
  have hW : append (m := 1) (n := 1) (unitTuple a) (unitTuple b) =
      besideLabels (unitTuple a 0) (unitTuple b) ∘ swapFirst 0 :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  have h₅ : ∀ {x : DiscEmbeddings orientation 2} (hx : x = halves) {U W W' : Fin 2 → A}
      (hU : U = W) (hU' : U = W') {B : A} (α : W 0 ⊗ W (Fin.succ 0) ≅ B)
      (α' : W' 0 ⊗ W' (Fin.succ 0) ≅ B), α = eqToIso (by rw [← hU, ← hU']) ≪≫ α' →
      σ.value.cast hx hU' ≪≫ halvesIso σ ψ W' ≪≫ α' =
        σ.value.cast hx hU ≪≫ halvesIso σ ψ W ≪≫ α := by
    intro x hx U W W' hU hU' B α α' e
    subst hU hU' e
    simp
  have h₃ := (key (slotFirst 1) (swapFirst 0) hswap (relabel_precomp_eq_select _ _).symm
    (append_eq_comp_slotFirst (unitTuple a) (unitTuple b))
    (appendEmb_whole halvesBack) (rfl : halvesBack = _)
    (W := besideLabels (unitTuple a 0) (unitTuple b) ∘ swapFirst 0)
    (funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
    (h₄.symm.trans h) hW
    (halvesIso σ ψ (besideLabels (unitTuple a 0) (unitTuple b) ∘ swapFirst 0))).trans
    ((congrArg (_ ≪≫ ·) (Iso.trans_refl _).symm).trans
      ((h₅ (h₄.symm.trans h) (rfl : append (m := 1) (n := 1) (unitTuple a) (unitTuple b) = _) hW
        (Iso.refl (unitTuple a 0 ⊗ unitTuple b 0)) (Iso.refl (unitTuple a 0 ⊗ unitTuple b 0))
        (Iso.refl_trans _).symm).trans (congrArg (_ ≪≫ ·) (Iso.trans_refl _))))
  have fin : ∀ {D₀ D₁ D₂ D₃ M P P' Q Q' : A} (F : D₀ ≅ D₁) (c₁ : D₁ ≅ D₂) (R : D₁ ≅ D₃)
      (B : D₃ ≅ P ⊗ Q') (c : D₀ ≅ D₂) (f : D₂ ≅ M) (wM : M ≅ P ⊗ Q)
      (α : P ≅ P') (β : Q ≅ Q') (α' : P' ≅ P) (β' : Q' ≅ Q)
      (S : D₃ ≅ P ⊗ Q), α' = α.symm → β' = β.symm → B = S ≪≫ whiskerLeftIso P β →
      R ≪≫ S = c₁ ≪≫ f ≪≫ wM → F ≪≫ c₁ = c →
      F ≪≫ (R ≪≫ B) ≪≫ whiskerRightIso α Q' =
        c ≪≫ f ≪≫ wM ≪≫ (α'.symm ⊗ᵢ β'.symm) := by
    intro D₀ D₁ D₂ D₃ M P P' Q Q' F c₁ R B c f wM α β α' β' S ea eb eB eR ec
    subst ea eb eB ec
    refine Iso.ext ?_
    have eR' := congrArg Iso.hom eR
    simp only [Iso.trans_hom] at eR'
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_symm_eq,
      tensorIso_hom, Category.assoc]
    rw [reassoc_of% eR', tensorHom_def']
  refine h₁.trans ?_
  refine fin _ _ _ _ _ _ _ _ (eqToIso (unitTuple_zero b) ≪≫ (ψ.app b).symm) _ _
    (σ.value.cast (appendEmb_whole halvesBack) rfl ≪≫
      halvesBackIso σ ψ (besideLabels (unitTuple a 0) (unitTuple b))) ?_ ?_
    (h₂.trans (Iso.trans_assoc _ _ _).symm) h₃ (σ.cast_trans _ _ _ _)
  all_goals
    rw [wholeIso_unitTuple]
    exact Iso.ext (by simp)

/-- The numbered comparison is natural in the labels. -/
theorem pairCast_natural {f : Emb (Fin n₁)} {Y Y' : Fin n₁ → A} {g : Emb (Fin n₀)}
    {X X' : Fin n₀ → A} {e : DiscEmbeddings orientation (n₁ + n₀)} {Z Z' : Fin (n₁ + n₀) → A}
    (he : e = trailMap (rightHalf n₁ f) n₀ g) (hZ : Z = append X Y) (hZ' : Z' = append X' Y')
    (G : Z ⟶ Z') (a : X ⟶ X') (b : Y ⟶ Y')
    (hG : G ≫ eqToHom hZ' = eqToHom hZ ≫ appendMap a b) :
    ((σ.value _).obj ⟨e⟩).map G ≫ (pairCast σ ψ f Y' g X' he hZ').hom =
      (pairCast σ ψ f Y g X he hZ).hom ≫
        (((σ.value n₀).obj ⟨g⟩).map a ⊗ₘ ((σ.value n₁).obj ⟨f⟩).map b) := by
  subst he hZ hZ'
  obtain rfl : G = appendMap a b := by simpa using hG
  have hab : appendMap a b = appendMap a (𝟙 Y) ≫ appendMap (𝟙 X') b := by
    rw [← appendMap_comp, Category.comp_id, Category.id_comp]
  have key : ∀ {p q r p' q' r' : A} (M : p ⟶ r) (M₁ : p ⟶ q) (M₂ : q ⟶ r) (P : p ≅ p')
      (P₁ : q ≅ q') (P₂ : r ≅ r') (N : p' ⟶ r') (N₁ : p' ⟶ q') (N₂ : q' ⟶ r'),
      M = M₁ ≫ M₂ → M₁ ≫ P₁.hom = P.hom ≫ N₁ → M₂ ≫ P₂.hom = P₁.hom ≫ N₂ → N = N₁ ≫ N₂ →
      M ≫ (Iso.refl r ≪≫ P₂).hom = (Iso.refl p ≪≫ P).hom ≫ N := by
    intro p q r p' q' r' M M₁ M₂ P P₁ P₂ N N₁ N₂ hM h₁ h₂ hN
    simp [hM, hN, h₂, reassoc_of% h₁]
  exact key _ _ _ _ (pairAt σ ψ f Y g X') _ _ _ _
    ((congrArg (((σ.value _).obj ⟨_⟩).map) hab).trans (Functor.map_comp _ _ _))
    (pairAt_natural σ ψ f Y g a) (pairAt_natural_behind σ ψ b g X')
    (tensorHom_def _ _)

/-- It is natural in the labels. -/
theorem besideValue_natural {u : K₀ ⊕ K₁ ≃ K} {e : Emb K} {e₀ : Emb K₀} {e₁ : Emb K₁}
    (h : IsBeside u e e₀ e₁) {X Z : K → A} {X₀ Z₀ : K₀ → A} {X₁ Z₁ : K₁ → A}
    (h₀ : ∀ i, X (u (Sum.inl i)) = X₀ i) (h₁ : ∀ j, X (u (Sum.inr j)) = X₁ j)
    (k₀ : ∀ i, Z (u (Sum.inl i)) = Z₀ i) (k₁ : ∀ j, Z (u (Sum.inr j)) = Z₁ j)
    (g : X ⟶ Z) (g₀ : X₀ ⟶ Z₀) (g₁ : X₁ ⟶ Z₁)
    (hg₀ : ∀ i, g (u (Sum.inl i)) ≫ eqToHom (k₀ i) = eqToHom (h₀ i) ≫ g₀ i)
    (hg₁ : ∀ j, g (u (Sum.inr j)) ≫ eqToHom (k₁ j) = eqToHom (h₁ j) ≫ g₁ j) :
    ((value σ K).obj ⟨e⟩).map g ≫ (besideValue σ ψ h k₀ k₁).hom =
      (besideValue σ ψ h h₀ h₁).hom ≫
        (((value σ K₀).obj ⟨e₀⟩).map g₀ ⊗ₘ ((value σ K₁).obj ⟨e₁⟩).map g₁) := by
  let q₀ := numbering K₀
  let q₁ := numbering K₁
  let Q := besideNumbering u q₀ q₁
  have hG : (fun i => g (Q i) : X ∘ Q ⟶ Z ∘ Q) ≫
      eqToHom (comp_besideNumbering u q₀ q₁ k₀ k₁) =
        eqToHom (comp_besideNumbering u q₀ q₁ h₀ h₁) ≫
          appendMap (fun i => g₀ (q₀ i)) (fun j => g₁ (q₁ j)) := by
    have key : ∀ {p p' : K} (hp : p = p') {a b c d : A} (r : Z p = b) (r' : X p = a)
        (G : a ⟶ b) (t : b = c) (t' : a = d) (G' : d ⟶ c) (k : Z p' = c) (l : X p' = d),
        g p' ≫ eqToHom k = eqToHom l ≫ G' → G ≫ eqToHom t = eqToHom t' ≫ G' →
        g p ≫ eqToHom r = eqToHom r' ≫ G := by
      intro p p' hp a b c d r r' G t t' G' k l hg hG
      subst hp r r' t t'
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hg hG ⊢
      exact hg.trans hG.symm
    refine funext fun i => ?_
    show g (Q i) ≫ eqToHom (comp_besideNumbering u q₀ q₁ k₀ k₁) i =
      eqToHom (comp_besideNumbering u q₀ q₁ h₀ h₁) i ≫ appendMap _ _ i
    rw [Functor.eqToHom_proj, Functor.eqToHom_proj]
    refine forall_append (P := fun i => g (Q i) ≫
        eqToHom (congrFun (comp_besideNumbering u q₀ q₁ k₀ k₁) i) =
      eqToHom (congrFun (comp_besideNumbering u q₀ q₁ h₀ h₁) i) ≫ appendMap _ _ i)
      (fun i => key (besideNumbering_front u q₀ q₁ i) _ _ _ _ _ _ _ _ (hg₀ (q₀ i))
        (appendMap_front _ _ i))
      (fun j => key (besideNumbering_back u q₀ q₁ j) _ _ _ _ _ _ _ _ (hg₁ (q₁ j))
        (appendMap_back _ _ j)) i
  have key : ∀ {a a' b b' x x' y y' x₁ x₁' y₁ y₁' : A} (αX : b ≅ a) (αZ : b' ≅ a')
      (M : a ⟶ a') (m : b ⟶ b') (P : b ≅ x ⊗ y) (P' : b' ≅ x' ⊗ y') (r₀ : x ⟶ x') (r₁ : y ⟶ y')
      (β₀ : x ≅ x₁) (β₁ : y ≅ y₁) (β₀' : x' ≅ x₁') (β₁' : y' ≅ y₁') (R₀ : x₁ ⟶ x₁')
      (R₁ : y₁ ⟶ y₁'), m ≫ αZ.hom = αX.hom ≫ M → m ≫ P'.hom = P.hom ≫ (r₀ ⊗ₘ r₁) →
      r₀ ≫ β₀'.hom = β₀.hom ≫ R₀ → r₁ ≫ β₁'.hom = β₁.hom ≫ R₁ →
      M ≫ (αZ.symm ≪≫ P' ≪≫ (β₀' ⊗ᵢ β₁')).hom =
        (αX.symm ≪≫ P ≪≫ (β₀ ⊗ᵢ β₁)).hom ≫ (R₀ ⊗ₘ R₁) := by
    intro a a' b b' x x' y y' x₁ x₁' y₁ y₁' αX αZ M m P P' r₀ r₁ β₀ β₁ β₀' β₁' R₀ R₁ ha hP hb hc
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Category.assoc,
      tensorHom_comp_tensorHom]
    rw [← hb, ← hc, ← tensorHom_comp_tensorHom, ← reassoc_of% hP,
      show M = αX.inv ≫ m ≫ αZ.hom by rw [ha, Iso.inv_hom_id_assoc]]
    simp
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ (atNumbering_natural σ Q e g)
    (pairCast_natural σ ψ (h.numbered_eq q₀ q₁) _ _ _ _ _ hG)
    (atNumbering_natural σ q₀ e₀ g₀) (atNumbering_natural σ q₁ e₁ g₁)

/-- The numbered comparison follows isotopies of both families. -/
theorem pairCast_transport {f f' : Emb (Fin n₁)} {Y : Fin n₁ → A} {g g' : Emb (Fin n₀)}
    {X : Fin n₀ → A} {e e' : DiscEmbeddings orientation (n₁ + n₀)} {Z : Fin (n₁ + n₀) → A}
    (p : Path e e') (p₀ : Path g g') (p₁ : Path f f')
    (hp : ∀ t, p t = trailMap (rightHalf n₁ (p₁ t)) n₀ (p₀ t))
    (he : e = trailMap (rightHalf n₁ f) n₀ g) (he' : e' = trailMap (rightHalf n₁ f') n₀ g')
    (hZ : Z = append X Y) :
    σ.value.transport p Z ≪≫ pairCast σ ψ f' Y g' X he' hZ =
      pairCast σ ψ f Y g X he hZ ≪≫
        (σ.value.transport p₀ X ⊗ᵢ σ.value.transport p₁ Y) := by
  subst he he' hZ
  let F : C(Emb (Fin n₁) × Emb (Fin n₀), DiscEmbeddings orientation (n₁ + n₀)) :=
    (appendEmb n₁ n₀).comp ((rightHalf n₁).prodMap (ContinuousMap.id _))
  obtain rfl : p = (p₁.prod p₀).map F.continuous := Path.ext (funext hp)
  have hh : ((p₁.prod p₀).map F.continuous).Homotopic
      ((((p₁.prod (Path.refl g))).map F.continuous).trans
        (((Path.refl f').prod p₀).map F.continuous)) := by
    rw [← Path.map_trans, Path.trans_prod_eq_prod_trans]
    exact (show (p₁.prod p₀).Homotopic _ from ⟨Path.Homotopic.prodHomotopy
      (Path.Homotopy.transRefl p₁).symm (Path.Homotopy.reflTrans p₀).symm⟩).map ⟨_, F.continuous⟩
  have hc : σ.value.transport ((p₁.prod p₀).map F.continuous) (append X Y) =
      σ.value.transport ((p₁.prod (Path.refl g)).map F.continuous) (append X Y) ≪≫
        σ.value.transport (((Path.refl f').prod p₀).map F.continuous) (append X Y) :=
    Iso.ext (congr_app ((congrArg ((σ.value (n₁ + n₀)).map (X := ⟨_⟩) (Y := ⟨_⟩))
      (Quotient.sound hh)).trans ((σ.value (n₁ + n₀)).map_comp
        (X := ⟨_⟩) (Y := ⟨_⟩) (Z := ⟨_⟩) (Path.Homotopic.Quotient.mk _)
        (Path.Homotopic.Quotient.mk _))) (append X Y))
  have key : ∀ {b c d x x' y y' : A} (T : b ≅ d) (T₁ : b ≅ c) (T₀ : c ≅ d) (P : b ≅ x ⊗ y)
      (P₁ : c ≅ x ⊗ y') (P' : d ≅ x' ⊗ y') (r₀ : x ≅ x') (r₁ : y ≅ y'),
      T = T₁ ≪≫ T₀ → T₁ ≪≫ P₁ = P ≪≫ whiskerLeftIso x r₁ →
      T₀ ≪≫ P' = P₁ ≪≫ whiskerRightIso r₀ y' →
      T ≪≫ Iso.refl d ≪≫ P' = (Iso.refl b ≪≫ P) ≪≫ (r₀ ⊗ᵢ r₁) := by
    intro b c d x x' y y' T T₁ T₀ P P₁ P' r₀ r₁ hT h₁ h₀
    subst hT
    refine Iso.ext ?_
    have h₁' := congrArg Iso.hom h₁
    have h₀' := congrArg Iso.hom h₀
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h₁' h₀'
    simp only [Iso.trans_hom, Iso.refl_hom, Category.id_comp, tensorIso_hom, Category.assoc]
    rw [h₀', reassoc_of% h₁', tensorHom_def']
  exact key _ _ _ _ _ _ _ _ hc (pairAt_transport_behind σ ψ p₁ g X)
    (pairAt_transport σ ψ f' Y p₀ X)

/-- It follows isotopies of both families. -/
theorem besideValue_transport {u : K₀ ⊕ K₁ ≃ K} {e e' : Emb K} {e₀ e₀' : Emb K₀}
    {e₁ e₁' : Emb K₁} (p : Path e e') (p₀ : Path e₀ e₀') (p₁ : Path e₁ e₁')
    (hp : ∀ t, IsBeside u (p t) (p₀ t) (p₁ t)) (h : IsBeside u e e₀ e₁)
    (h' : IsBeside u e' e₀' e₁') {X : K → A} {X₀ : K₀ → A} {X₁ : K₁ → A}
    (h₀ : ∀ i, X (u (Sum.inl i)) = X₀ i) (h₁ : ∀ j, X (u (Sum.inr j)) = X₁ j) :
    valueTransport σ p X ≪≫ besideValue σ ψ h' h₀ h₁ =
      besideValue σ ψ h h₀ h₁ ≪≫ (valueTransport σ p₀ X₀ ⊗ᵢ valueTransport σ p₁ X₁) := by
  let q₀ := numbering K₀
  let q₁ := numbering K₁
  let Q := besideNumbering u q₀ q₁
  exact beside_comm _ _ _ _ _ _ _ _ _ _ _ _ _ _ (atNumbering_transport σ Q p X).symm
    (pairCast_transport σ ψ (p.map (numbered Q).continuous)
      (p₀.map (numbered q₀).continuous) (p₁.map (numbered q₁).continuous)
      (fun t => (hp t).numbered_eq q₀ q₁) _ _ _)
    (atNumbering_transport σ q₀ p₀ X₀).symm (atNumbering_transport σ q₁ p₁ X₁).symm

omit [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
/-- The value at a numbered whole disc. -/
def wholeAt (q : Fin 1 ≃ K) (e : Emb K) (he : numbered q e = whole) (X : K → A) :
    valueObj σ e X ≅ X (q 0) :=
  (atNumbering σ q e X).symm ≪≫ σ.value.cast he rfl ≪≫ wholeIso σ ψ (X ∘ q)

/-- Two whole discs are the splitting of one. -/
theorem besideValue_whole {u : K₀ ⊕ K₁ ≃ K} {e : Emb K} {e₀ : Emb K₀} {e₁ : Emb K₁}
    (h : IsBeside u e e₀ e₁) {X : K → A} {X₀ : K₀ → A} {X₁ : K₁ → A}
    (h₀ : ∀ i, X (u (Sum.inl i)) = X₀ i) (h₁ : ∀ j, X (u (Sum.inr j)) = X₁ j)
    (q₀ : Fin 1 ≃ K₀) (q₁ : Fin 1 ≃ K₁) (he₀ : numbered q₀ e₀ = whole)
    (he₁ : numbered q₁ e₁ = whole) {M : Type} [TopologicalSpace M] [DiscreteTopology M]
    [Finite M] (p : Fin 1 ≃ M) {eM : Emb M} (heM : numbered p eM = whole) {W : M → A}
    (he : numbered (besideNumbering (n₀ := 1) (n₁ := 1) u q₀ q₁) e =
      (DiscConfiguration.pair 0).precomp (numbered p eM))
    (hX : (DiscTuple.merge A 0).obj (X ∘ besideNumbering (n₀ := 1) (n₁ := 1) u q₀ q₁) = W ∘ p)
    (hW : W (p 0) = X₀ (q₀ 0) ⊗ X₁ (q₁ 0)) :
    besideValue σ ψ h h₀ h₁ =
      opAt σ (fuseOp σ 0).op (besideNumbering (n₀ := 1) (n₁ := 1) u q₀ q₁) p he hX ≪≫ wholeAt σ ψ p eM heM W ≪≫
        eqToIso hW ≪≫
          ((wholeAt σ ψ q₀ e₀ he₀ X₀).symm ⊗ᵢ (wholeAt σ ψ q₁ e₁ he₁ X₁).symm) := by
  have key : ∀ {f g : Emb (Fin 1)} (hf : f = whole) (hg : g = whole) {Y U : Fin 1 → A}
      {x : DiscEmbeddings orientation 2} (hx : x = trailMap (rightHalf 1 f) 1 g)
      {Z : Fin 2 → A} (hZ : Z = append (m := 1) (n := 1) U Y)
      {d : DiscEmbeddings orientation 1} (hd : d = whole)
      (hxd : x = (DiscConfiguration.pair 0).precomp d) {V : Fin 1 → A}
      (hV : (DiscTuple.merge A 0).obj Z = V) (hV0 : V 0 = U 0 ⊗ Y 0)
      {a aV aU aY : A} (α : σ.value.obj x Z ≅ a) (αV : σ.value.obj d V ≅ aV)
      (αU : σ.value.obj g U ≅ aU) (αY : σ.value.obj f Y ≅ aY),
      α.symm ≪≫ pairCast σ ψ f Y g U hx hZ ≪≫ (αU ⊗ᵢ αY) =
        (α.symm ≪≫ σ.value.cast hxd rfl ≪≫ (fuseOp σ 0).op.app d Z ≪≫
          σ.value.cast rfl hV ≪≫ αV) ≪≫
        (αV.symm ≪≫ σ.value.cast hd rfl ≪≫ wholeIso σ ψ V) ≪≫ eqToIso hV0 ≪≫
          ((αU.symm ≪≫ σ.value.cast hg rfl ≪≫ wholeIso σ ψ U).symm ⊗ᵢ
            (αY.symm ≪≫ σ.value.cast hf rfl ≪≫ wholeIso σ ψ Y).symm) := by
    intro f g hf hg Y U x hx Z hZ d hd hxd V hV hV0 a aV aU aY α αV αU αY
    subst hf hg hd hV hZ hxd
    have fin : ∀ {b b' V sU sY P Q a aV aU aY : A} (α : b ≅ a) (F : b ≅ V) (αV : V ≅ aV)
        (wV : V ≅ P ⊗ Q) (αU : sU ≅ aU) (αY : sY ≅ aY) (wU : sU ≅ P) (wY : sY ≅ Q)
        (c₁ : b ≅ b') (c₂ : b' ≅ b), c₁ ≪≫ c₂ = Iso.refl b →
        α.symm ≪≫ (c₁ ≪≫ (c₂ ≪≫ F ≪≫ wV ≪≫ (wU.symm ⊗ᵢ wY.symm))) ≪≫
            (αU ⊗ᵢ αY) =
          (α.symm ≪≫ Iso.refl b ≪≫ F ≪≫ Iso.refl V ≪≫ αV) ≪≫
            (αV.symm ≪≫ Iso.refl V ≪≫ wV) ≪≫ Iso.refl (P ⊗ Q) ≪≫
              ((αU.symm ≪≫ Iso.refl sU ≪≫ wU).symm ⊗ᵢ (αY.symm ≪≫ Iso.refl sY ≪≫ wY).symm) := by
      intro b b' V sU sY P Q a aV aU aY α F αV wV αU αY wU wY c₁ c₂ hc
      refine Iso.ext ?_
      have hc' := congrArg Iso.hom hc
      simp only [Iso.trans_hom, Iso.refl_hom] at hc'
      simp [tensorHom_comp_tensorHom, reassoc_of% hc']
    exact (congrArg (fun i => α.symm ≪≫ (σ.value.cast hx rfl ≪≫ i) ≪≫ (αU ⊗ᵢ αY))
      (pairAt_whole σ ψ U Y hx.symm)).trans (fin (P := U 0) (Q := Y 0) α
        (DiscValue.fuseAt σ.fuse whole (append (m := 1) (n := 1) U Y)) αV (wholeIso σ ψ _) αU αY
        (wholeIso σ ψ U) (wholeIso σ ψ Y) _ _ ((σ.cast_trans _ _ _ _).trans (σ.cast_refl _ _)))
  rw [besideValue_eq σ ψ h h₀ h₁ q₀ q₁]
  exact key he₁ he₀ (Y := X₁ ∘ q₁) (U := X₀ ∘ q₀) (h.numbered_eq q₀ q₁)
    (comp_besideNumbering u q₀ q₁ h₀ h₁) heM he hX hW _ _ _ _

end FactorizationHomology.Bridge.HalfPlane

end
