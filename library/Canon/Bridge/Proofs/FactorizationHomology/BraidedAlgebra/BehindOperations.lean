/-
Splitting and forgetting of bystanders commute with the operations in front.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Bystanders
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Operations

/-!
# Operations among bystanders

Splitting or forgetting the first bystander is a transformation of trailing cocones, as operations
in different discs commute.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.trailFuseBehind`, `trailUnitBehind`.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u vE uE

variable {s r : ℕ}

/-- A numbering whose first member is the first bystander, the others in their order. -/
def backFirstFun (r : ℕ) : Fin (s + r + 1) → Fin (s + 1 + r) :=
  Fin.cons (back 0) (append (fun i => front i) fun j => back j.succ)

/-- A numbering whose first members are the first two bystanders, the others in their order. -/
def backTwoFun (r : ℕ) : Fin (s + r + 2) → Fin (s + 2 + r) :=
  Fin.cons (back 0) (Fin.cons (back (Fin.succ 0))
    (append (fun i => front i) fun j => back j.succ.succ))

/-- It lists every place once. -/
theorem bijective_backFirstFun (r : ℕ) : Function.Bijective (backFirstFun (s := s) r) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨forall_append (P := fun p => ∃ q, backFirstFun r q = p) (fun i => ?_) (fun j => ?_),
    by simp; omega⟩
  · exact ⟨(front i).succ, append_front _ _ i⟩
  · refine Fin.cases ⟨0, rfl⟩ (fun j => ⟨(back j).succ, append_back _ _ j⟩) j

/-- It lists every place once. -/
theorem bijective_backTwoFun (r : ℕ) : Function.Bijective (backTwoFun (s := s) r) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨forall_append (P := fun p => ∃ q, backTwoFun r q = p) (fun i => ?_) (fun j => ?_),
    by simp; omega⟩
  · exact ⟨(front i).succ.succ, append_front _ _ i⟩
  · exact Fin.cases ⟨0, rfl⟩ (Fin.cases ⟨Fin.succ 0, rfl⟩
      fun j => ⟨(back j).succ.succ, append_back _ _ j⟩) j

/-- The first bystander first. -/
def backFirst (s r : ℕ) : Fin (s + r + 1) ≃ Fin (s + 1 + r) :=
  Equiv.ofBijective _ (bijective_backFirstFun r)

/-- The first two bystanders first. -/
def backTwo (s r : ℕ) : Fin (s + r + 2) ≃ Fin (s + 2 + r) :=
  Equiv.ofBijective _ (bijective_backTwoFun r)

/-- The first bystander comes first. -/
@[simp]
theorem backFirst_zero : backFirst s r 0 = back 0 :=
  rfl

/-- The front keeps its order. -/
@[simp]
theorem backFirst_front (i : Fin r) : backFirst s r (front i).succ = front i :=
  append_front _ _ i

/-- The other bystanders keep their order. -/
@[simp]
theorem backFirst_back (j : Fin s) : backFirst s r (back j).succ = back j.succ :=
  append_back _ _ j

/-- The front keeps its order. -/
@[simp]
theorem backTwo_front (i : Fin r) : backTwo s r (front i).succ.succ = front i :=
  append_front _ _ i

/-- The other bystanders keep their order. -/
@[simp]
theorem backTwo_back (j : Fin s) : backTwo s r (back j).succ.succ = back j.succ.succ :=
  append_back _ _ j

variable {eL : Emb (Fin (s + 3))} {eK : Emb (Fin (s + 2))}

/-- The first two bystanders split the first one. -/
theorem numbered_backTwo (h₀ : ∀ z, eL.1 (0, z) = eK.1 (0, z))
    (h : Emb.select Fin.succ (Fin.succ_injective _) eL =
      (DiscConfiguration.pair s).precomp (Emb.select Fin.succ (Fin.succ_injective _) eK))
    (g : Emb (Fin r)) :
    numbered (backTwo s r) (appendEmb (s + 2) r (eL, g)) =
      (DiscConfiguration.pair (s + r)).precomp
        (numbered (backFirst s r) (appendEmb (s + 1) r (eK, g))) := by
  have hb : ∀ (j : Fin (s + 2)) z, (appendEmb (s + 2) r (eL, g)).1 (back j, z) =
      ((DiscConfiguration.pair s).precomp (Emb.select Fin.succ (Fin.succ_injective _) eK)).1
        (j, z) := fun j z =>
    (appendEmb_back eL g j z).trans (congrArg (fun x : Emb (Fin (s + 2)) => x.1 (j, z)) h)
  refine Emb.ext' (Fin.cases ?_ (Fin.cases ?_ fun i => ?_))
  · exact fun z => (hb 0 z).trans (appendEmb_back eK g 0 _).symm
  · exact fun z => (hb (Fin.succ 0) z).trans (appendEmb_back eK g 0 _).symm
  · intro z
    refine Eq.trans ?_ (apply_whole_disc
      (numbered (backFirst s r) (appendEmb (s + 1) r (eK, g))) i.succ z (by simp)).symm
    refine forall_append (P := fun i =>
      (appendEmb (s + 2) r (eL, g)).1 (backTwo s r i.succ.succ, z) =
      (appendEmb (s + 1) r (eK, g)).1 (backFirst s r i.succ, z)) (fun l => ?_) (fun j => ?_) i
    · rw [backTwo_front, backFirst_front, appendEmb_front, appendEmb_front]
      exact h₀ _
    · rw [backTwo_back, backFirst_back]
      exact ((hb j.succ.succ z).trans (apply_whole_disc
        (Emb.select Fin.succ (Fin.succ_injective _) eK) j.succ z (by simp))).trans
        (appendEmb_back eK g j.succ z).symm

variable {eL' : Emb (Fin (s + 1))}

/-- The first bystander is forgotten. -/
theorem numbered_backFirst (h₀ : ∀ z, eL'.1 (0, z) = eK.1 (0, z))
    (h : Emb.select Fin.succ (Fin.succ_injective _) eL' =
      (DiscConfiguration.drop s).precomp (Emb.select Fin.succ (Fin.succ_injective _) eK))
    (g : Emb (Fin r)) :
    numbered (Equiv.refl _) (appendEmb s r (eL', g)) =
      (DiscConfiguration.drop (s + r)).precomp
        (numbered (backFirst s r) (appendEmb (s + 1) r (eK, g))) := by
  refine Emb.ext' fun i z => ?_
  refine Eq.trans ?_ (apply_whole_disc
      (numbered (backFirst s r) (appendEmb (s + 1) r (eK, g))) i.succ z (by simp)).symm
  refine forall_append (P := fun i => (appendEmb s r (eL', g)).1 (i, z) =
    (appendEmb (s + 1) r (eK, g)).1 (backFirst s r i.succ, z)) (fun l => ?_) (fun j => ?_) i
  · rw [backFirst_front, appendEmb_front, appendEmb_front]
    exact h₀ _
  · rw [backFirst_back]
    exact ((appendEmb_back eL' g j z).trans
      ((congrArg (fun x : Emb (Fin s) => x.1 (j, z)) h).trans (apply_whole_disc
        (Emb.select Fin.succ (Fin.succ_injective _) eK) j.succ z (by simp)))).trans
          (appendEmb_back eK g j.succ z).symm

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  (σ : DiscCocone k A E orientation)

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- The labels of a split bystander. -/
theorem merge_append_backTwo (X : Fin r → A) {Y : Fin (s + 2) → A} {Z : Fin (s + 1) → A}
    (h : (DiscTuple.merge A s).obj Y = Z) :
    (DiscTuple.merge A (s + r)).obj (append X Y ∘ backTwo s r) = append X Z ∘ backFirst s r := by
  subst h
  refine funext (Fin.cases ?_ (forall_append (fun l => ?_) fun j => ?_))
  · exact (congrArg₂ (· ⊗ ·) (append_back X Y 0) (append_back X Y (Fin.succ 0))).trans
      (append_back X ((DiscTuple.merge A s).obj Y) 0).symm
  · show append X Y (backTwo s r (front l).succ.succ) = append X _ (backFirst s r (front l).succ)
    rw [backTwo_front, backFirst_front, append_front, append_front]
  · show append X Y (backTwo s r (back j).succ.succ) = append X _ (backFirst s r (back j).succ)
    rw [backTwo_back, backFirst_back, append_back, append_back]
    rfl

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- The labels of a forgotten bystander. -/
theorem addUnit_append_backFirst (X : Fin r → A) {Y : Fin s → A} {Z : Fin (s + 1) → A}
    (h : (DiscTuple.addUnit A s).obj Y = Z) :
    (DiscTuple.addUnit A (s + r)).obj (append X Y ∘ Equiv.refl _) =
      append X Z ∘ backFirst s r := by
  subst h
  refine funext (Fin.cases ?_ (forall_append (fun l => ?_) fun j => ?_))
  · exact (append_back X ((DiscTuple.addUnit A s).obj Y) 0).symm
  · show append X Y (front l) = append X _ (backFirst s r (front l).succ)
    rw [backFirst_front, append_front, append_front]
  · show append X Y (back j) = append X _ (backFirst s r (back j).succ)
    rw [backFirst_back, append_back, append_back]
    rfl

/-- The value of a numbered family computed as that of a family indexed by its numbers. -/
def atFin {n : ℕ} (e : DiscEmbeddings orientation n) (X : Fin n → A) :
    σ.value.obj e X ≅ valueObj σ e X :=
  atNumbering σ (Equiv.refl (Fin n)) e X

/-- An operation is itself at the identical numberings. -/
theorem atFin_opAt {n m : ℕ} (O : NaturalOp σ n m) {eL : DiscEmbeddings orientation n}
    {eR : DiscEmbeddings orientation m} (he : eL = O.config.precomp eR) (X : Fin n → A) :
    σ.value.cast he rfl ≪≫ O.op.app eR X =
      atFin σ eL X ≪≫ opAt σ O.op (Equiv.refl _) (Equiv.refl _) he (X := O.label.obj X) rfl ≪≫
        (atFin σ eR (O.label.obj X)).symm := by
  refine Iso.ext ?_
  have key : ∀ {a b c d d' e : E} (α : a ≅ e) (f : a ⟶ b) (g : b ⟶ c) (β : c ≅ d),
      f ≫ g = α.hom ≫ (α.inv ≫ f ≫ g ≫ 𝟙 c ≫ β.hom) ≫ β.inv := fun α f g β => by simp
  exact key (d' := σ.value.obj eR (O.label.obj X)) _ _ _ _

/-- A move is the comparison along the permutation. -/
theorem atFin_reindex {n : ℕ} (τ : Equiv.Perm (Fin n)) {e e' : DiscEmbeddings orientation n}
    {X X' : Fin n → A} (he : e' = (DiscConfiguration.relabel τ).precomp e) (hX : X' = X ∘ τ) :
    σ.move τ he hX = atFin σ e' X' ≪≫
      reindex σ τ (he.trans (relabel_precomp_eq_select τ e)) hX ≪≫ (atFin σ e X).symm := by
  subst he hX
  have h := atNumbering_reindex σ τ (Equiv.refl (Fin n)) (e := e) (X := X)
    (e' := (DiscConfiguration.relabel τ).precomp e) (relabel_precomp_eq_select τ e)
    (rfl : X ∘ τ = _)
  have h' := atNumbering_trans_symm σ (τ := τ) (q := Equiv.refl (Fin n))
    (q' := (Equiv.refl (Fin n)).trans τ) rfl e X
  refine Eq.trans ?_ (((Iso.trans_assoc _ _ _).symm.trans
    ((congrArg (· ≪≫ _) h).trans ((Iso.trans_assoc _ _ _).trans
      (congrArg (_ ≪≫ ·) h')))).symm)
  exact (σ.cast_move _ _ _ _).symm

/-- A renumbering is the comparison along the bijection. -/
theorem atFin_reindex_renumber {n n' : ℕ} (τ : Fin n' ≃ Fin n)
    {e : DiscEmbeddings orientation n} {e' : DiscEmbeddings orientation n'} {X : Fin n → A}
    {X' : Fin n' → A} (he : e' = Emb.select τ τ.injective e) (hX : X' = X ∘ τ) :
    renumber σ τ he hX =
      atFin σ e' X' ≪≫ reindex σ τ he hX ≪≫ (atFin σ e X).symm := by
  obtain rfl : n' = n := Fin.equiv_iff_eq.1 ⟨τ⟩
  exact atFin_reindex σ τ (he.trans (relabel_precomp_eq_select τ e).symm) hX

omit [Preadditive E] in
/-- Squares side by side. -/
theorem comm_conj {Z Z' V V' W W' U U' : E} {g₀ : Z ⟶ Z'} {a₁ : Z ≅ V} {a₂ : Z' ≅ V'}
    {g₁ : V ⟶ V'} {o₁ : V ≅ W} {o₂ : V' ≅ W'} {f₁ : W ⟶ W'} {b₁ : U ≅ W} {b₂ : U' ≅ W'}
    {f₀ : U ⟶ U'} (h₁ : g₀ ≫ a₂.hom = a₁.hom ≫ g₁) (h₂ : f₀ ≫ b₂.hom = b₁.hom ≫ f₁)
    (h₃ : g₁ ≫ o₂.hom = o₁.hom ≫ f₁) :
    g₀ ≫ (a₂ ≪≫ o₂ ≪≫ b₂.symm).hom = (a₁ ≪≫ o₁ ≪≫ b₁.symm).hom ≫ f₀ := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₃,
    show f₀ = b₁.hom ≫ f₁ ≫ b₂.inv by rw [← reassoc_of% h₂]; simp]
  simp

/-- A natural operation at numberings, between numbered families. -/
def finOp {n m n' m' : ℕ} (O : NaturalOp σ n m) (q' : Fin n ≃ Fin n') (q : Fin m ≃ Fin m')
    {e' : DiscEmbeddings orientation n'} {e : DiscEmbeddings orientation m'}
    {X' : Fin n' → A} {X : Fin m' → A} (he : numbered q' e' = O.config.precomp (numbered q e))
    (hX : O.label.obj (X' ∘ q') = X ∘ q) : σ.value.obj e' X' ≅ σ.value.obj e X :=
  atFin σ e' X' ≪≫ opAt σ O.op q' q he hX ≪≫ (atFin σ e X).symm

/-- It is natural in the labels. -/
theorem finOp_natural {n m n' m' : ℕ} (O : NaturalOp σ n m) (q' : Fin n ≃ Fin n')
    (q : Fin m ≃ Fin m') {e' : DiscEmbeddings orientation n'} {e : DiscEmbeddings orientation m'}
    {X' Y' : Fin n' → A} {X Y : Fin m' → A}
    (he : numbered q' e' = O.config.precomp (numbered q e))
    (hX : O.label.obj (X' ∘ q') = X ∘ q) (hY : O.label.obj (Y' ∘ q') = Y ∘ q)
    (g : X' ⟶ Y') (f : X ⟶ Y)
    (h : O.label.map (fun i => g (q' i)) ≫ eqToHom hY = eqToHom hX ≫ fun i => f (q i)) :
    ((σ.value n').obj ⟨e'⟩).map g ≫ (finOp σ O q' q he hY).hom =
      (finOp σ O q' q he hX).hom ≫ ((σ.value m').obj ⟨e⟩).map f := by
  have a := atNumbering_natural σ (Equiv.refl (Fin n')) e' g
  have b := atNumbering_natural σ (Equiv.refl (Fin m')) e f
  have c := opAt_natural σ O q' q he hX hY g f h
  exact comm_conj a b c

/-- It commutes with transport. -/
theorem finOp_transport {n m n' m' : ℕ} (O : NaturalOp σ n m) (q' : Fin n ≃ Fin n')
    (q : Fin m ≃ Fin m') {e' f' : DiscEmbeddings orientation n'}
    {e f : DiscEmbeddings orientation m'} (p : Path e f) (t : Path e' f')
    (ht : ∀ x, numbered q' (t x) = O.config.precomp (numbered q (p x)))
    {X' : Fin n' → A} {X : Fin m' → A} (he : numbered q' e' = O.config.precomp (numbered q e))
    (hf : numbered q' f' = O.config.precomp (numbered q f))
    (hX : O.label.obj (X' ∘ q') = X ∘ q) :
    (σ.value.transport t X').hom ≫ (finOp σ O q' q hf hX).hom =
      (finOp σ O q' q he hX).hom ≫ (σ.value.transport p X).hom := by
  have a := congrArg Iso.hom (atNumbering_transport σ (Equiv.refl (Fin n')) t X')
  have b := congrArg Iso.hom (atNumbering_transport σ (Equiv.refl (Fin m')) p X)
  have c := congrArg Iso.hom (opAt_transport σ O q' q p t ht he hf hX)
  exact comm_conj a b c

omit [Preadditive E] in
/-- Equal composites between two changes of frame. -/
theorem conj_trans {Z V W W' U U' T S : E} {a : Z ≅ V} {o₁ : V ≅ W} {b : U ≅ W} {o₂ : W ≅ S}
    {d : T ≅ S} {o₁' : V ≅ W'} {b' : U' ≅ W'} {o₂' : W' ≅ S}
    (h : o₁ ≪≫ o₂ = o₁' ≪≫ o₂') :
    (a ≪≫ o₁ ≪≫ b.symm) ≪≫ b ≪≫ o₂ ≪≫ d.symm =
      (a ≪≫ o₁' ≪≫ b'.symm) ≪≫ b' ≪≫ o₂' ≪≫ d.symm := by
  refine Iso.ext ?_
  replace h := congrArg Iso.hom h
  simp only [Iso.trans_hom] at h
  simp [reassoc_of% h]

/-- Splittings in two discs commute, at sums of any form. -/
theorem finOp_fuse_fuse {R n₁ n₂ s₁' s₂' a₀ a₁ a₁' a₂ : ℕ} (en₁ : n₁ = R + 2) (en₂ : n₂ = R + 1)
    (es₁ : s₁' = R + 2) (es₂ : s₂' = R + 1)
    {p₁' : Fin (n₁ + 2) ≃ Fin a₀} {p₁ : Fin (n₁ + 1) ≃ Fin a₁}
    {p₂' : Fin (n₂ + 2) ≃ Fin a₁} {p₂ : Fin (n₂ + 1) ≃ Fin a₂}
    {q₁' : Fin (s₁' + 2) ≃ Fin a₀} {q₁ : Fin (s₁' + 1) ≃ Fin a₁'}
    {q₂' : Fin (s₂' + 2) ≃ Fin a₁'} {q₂ : Fin (s₂' + 1) ≃ Fin a₂}
    {e : DiscEmbeddings orientation a₀} {e₁ : DiscEmbeddings orientation a₁}
    {e₁' : DiscEmbeddings orientation a₁'} {e₂ : DiscEmbeddings orientation a₂}
    {X : Fin a₀ → A} {X₁ : Fin a₁ → A} {X₁' : Fin a₁' → A} {X₂ : Fin a₂ → A}
    (h₁ : numbered p₁' e = (DiscConfiguration.pair n₁).precomp (numbered p₁ e₁))
    (hX₁ : (DiscTuple.merge A n₁).obj (X ∘ p₁') = X₁ ∘ p₁)
    (h₂ : numbered p₂' e₁ = (DiscConfiguration.pair n₂).precomp (numbered p₂ e₂))
    (hX₂ : (DiscTuple.merge A n₂).obj (X₁ ∘ p₂') = X₂ ∘ p₂)
    (h₁' : numbered q₁' e = (DiscConfiguration.pair s₁').precomp (numbered q₁ e₁'))
    (hX₁' : (DiscTuple.merge A s₁').obj (X ∘ q₁') = X₁' ∘ q₁)
    (h₂' : numbered q₂' e₁' = (DiscConfiguration.pair s₂').precomp (numbered q₂ e₂))
    (hX₂' : (DiscTuple.merge A s₂').obj (X₁' ∘ q₂') = X₂ ∘ q₂)
    {c d : Fin n₁} {a b : Fin s₁'} (hd₀ : p₂' 0 = p₁ d.succ)
    (hc₁ : p₂' (Fin.succ 0) = p₁ c.succ)
    (hd : q₁' 0 = p₁' d.succ.succ) (hc : q₁' (Fin.succ 0) = p₁' c.succ.succ)
    (ha₀ : q₂' 0 = q₁ a.succ) (hb₁ : q₂' (Fin.succ 0) = q₁ b.succ)
    (ha : q₁' a.succ.succ = p₁' 0) (hb : q₁' b.succ.succ = p₁' (Fin.succ 0)) :
    finOp σ (fuseOp σ n₁) p₁' p₁ h₁ hX₁ ≪≫ finOp σ (fuseOp σ n₂) p₂' p₂ h₂ hX₂ =
      finOp σ (fuseOp σ s₁') q₁' q₁ h₁' hX₁' ≪≫ finOp σ (fuseOp σ s₂') q₂' q₂ h₂' hX₂' := by
  subst en₁ en₂ es₁ es₂
  exact conj_trans (opAt_fuse_fuse σ h₁ hX₁ h₂ hX₂ h₁' hX₁' h₂' hX₂' hd₀ hc₁ hd hc ha₀ hb₁ ha hb)

/-- A splitting and a forgetting commute, at sums of any form. -/
theorem finOp_fuse_unit {R n₁ n₂ s₁' s₂' a₀ a₁ a₁' a₂ : ℕ} (en₁ : n₁ = R) (en₂ : n₂ = R + 1)
    (es₁ : s₁' = R + 2) (es₂ : s₂' = R + 1)
    {p₁' : Fin (n₁ + 2) ≃ Fin a₀} {p₁ : Fin (n₁ + 1) ≃ Fin a₁}
    {p₂' : Fin n₂ ≃ Fin a₁} {p₂ : Fin (n₂ + 1) ≃ Fin a₂}
    {q₁' : Fin s₁' ≃ Fin a₀} {q₁ : Fin (s₁' + 1) ≃ Fin a₁'}
    {q₂' : Fin (s₂' + 2) ≃ Fin a₁'} {q₂ : Fin (s₂' + 1) ≃ Fin a₂}
    {e : DiscEmbeddings orientation a₀} {e₁ : DiscEmbeddings orientation a₁}
    {e₁' : DiscEmbeddings orientation a₁'} {e₂ : DiscEmbeddings orientation a₂}
    {X : Fin a₀ → A} {X₁ : Fin a₁ → A} {X₁' : Fin a₁' → A} {X₂ : Fin a₂ → A}
    (h₁ : numbered p₁' e = (DiscConfiguration.pair n₁).precomp (numbered p₁ e₁))
    (hX₁ : (DiscTuple.merge A n₁).obj (X ∘ p₁') = X₁ ∘ p₁)
    (h₂ : numbered p₂' e₁ = (DiscConfiguration.drop n₂).precomp (numbered p₂ e₂))
    (hX₂ : (DiscTuple.addUnit A n₂).obj (X₁ ∘ p₂') = X₂ ∘ p₂)
    (h₁' : numbered q₁' e = (DiscConfiguration.drop s₁').precomp (numbered q₁ e₁'))
    (hX₁' : (DiscTuple.addUnit A s₁').obj (X ∘ q₁') = X₁' ∘ q₁)
    (h₂' : numbered q₂' e₁' = (DiscConfiguration.pair s₂').precomp (numbered q₂ e₂))
    (hX₂' : (DiscTuple.merge A s₂').obj (X₁' ∘ q₂') = X₂ ∘ q₂)
    {a b : Fin s₁'} (ha₀ : q₂' 0 = q₁ a.succ) (hb₁ : q₂' (Fin.succ 0) = q₁ b.succ)
    (ha : q₁' a = p₁' 0) (hb : q₁' b = p₁' (Fin.succ 0)) :
    finOp σ (fuseOp σ n₁) p₁' p₁ h₁ hX₁ ≪≫ finOp σ (unitOp σ n₂) p₂' p₂ h₂ hX₂ =
      finOp σ (unitOp σ s₁') q₁' q₁ h₁' hX₁' ≪≫ finOp σ (fuseOp σ s₂') q₂' q₂ h₂' hX₂' := by
  subst en₁ en₂ es₁ es₂
  exact conj_trans (opAt_fuse_unit σ h₁ hX₁ h₂ hX₂ h₁' hX₁' h₂' hX₂' ha₀ hb₁ ha hb)

/-- Two forgettings commute, at sums of any form. -/
theorem finOp_unit_unit {R n₁ n₂ s₁' s₂' a₀ a₁ a₁' a₂ : ℕ} (en₁ : n₁ = R) (en₂ : n₂ = R + 1)
    (es₁ : s₁' = R) (es₂ : s₂' = R + 1)
    {p₁' : Fin n₁ ≃ Fin a₀} {p₁ : Fin (n₁ + 1) ≃ Fin a₁}
    {p₂' : Fin n₂ ≃ Fin a₁} {p₂ : Fin (n₂ + 1) ≃ Fin a₂}
    {q₁' : Fin s₁' ≃ Fin a₀} {q₁ : Fin (s₁' + 1) ≃ Fin a₁'}
    {q₂' : Fin s₂' ≃ Fin a₁'} {q₂ : Fin (s₂' + 1) ≃ Fin a₂}
    {e : DiscEmbeddings orientation a₀} {e₁ : DiscEmbeddings orientation a₁}
    {e₁' : DiscEmbeddings orientation a₁'} {e₂ : DiscEmbeddings orientation a₂}
    {X : Fin a₀ → A} {X₁ : Fin a₁ → A} {X₁' : Fin a₁' → A} {X₂ : Fin a₂ → A}
    (h₁ : numbered p₁' e = (DiscConfiguration.drop n₁).precomp (numbered p₁ e₁))
    (hX₁ : (DiscTuple.addUnit A n₁).obj (X ∘ p₁') = X₁ ∘ p₁)
    (h₂ : numbered p₂' e₁ = (DiscConfiguration.drop n₂).precomp (numbered p₂ e₂))
    (hX₂ : (DiscTuple.addUnit A n₂).obj (X₁ ∘ p₂') = X₂ ∘ p₂)
    (h₁' : numbered q₁' e = (DiscConfiguration.drop s₁').precomp (numbered q₁ e₁'))
    (hX₁' : (DiscTuple.addUnit A s₁').obj (X ∘ q₁') = X₁' ∘ q₁)
    (h₂' : numbered q₂' e₁' = (DiscConfiguration.drop s₂').precomp (numbered q₂ e₂))
    (hX₂' : (DiscTuple.addUnit A s₂').obj (X₁' ∘ q₂') = X₂ ∘ q₂) (hne : p₂ 0 ≠ q₂ 0) :
    finOp σ (unitOp σ n₁) p₁' p₁ h₁ hX₁ ≪≫ finOp σ (unitOp σ n₂) p₂' p₂ h₂ hX₂ =
      finOp σ (unitOp σ s₁') q₁' q₁ h₁' hX₁' ≪≫ finOp σ (unitOp σ s₂') q₂' q₂ h₂' hX₂' := by
  subst en₁ en₂ es₁ es₂
  exact conj_trans (opAt_unit_unit σ h₁ hX₁ h₂ hX₂ h₁' hX₁' h₂' hX₂' hne)

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- One map between changes of frame. -/
theorem eqToHom_sandwich {a a' u v w b : A} (g : u ⟶ v) (p : a = u) (q : v = w) (t : w = b)
    (p' : a = a') (t' : a' = u) (q' : v = b) :
    (eqToHom p ≫ g ≫ eqToHom q) ≫ eqToHom t =
      eqToHom p' ≫ eqToHom t' ≫ g ≫ eqToHom q' := by
  subst_vars
  simp

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- At a bystander a map of labels in front is trivial. -/
theorem appendMap_id_back {t : ℕ} {Y : Fin t → A} {X X' : Fin r → A} (f : X ⟶ X') (j : Fin t) :
    appendMap f (𝟙 Y) (back j) = eqToHom ((append_back X Y j).trans (append_back X' Y j).symm) := by
  rw [(comp_eqToHom_iff _ _ _).1 (appendMap_back f (𝟙 Y) j)]
  simp

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- A map of labels in front, at equal places. -/
theorem appendMap_id_congr {t : ℕ} {Y : Fin t → A} {X X' : Fin r → A} (f : X ⟶ X')
    {p p' : Fin (t + r)} (h : p = p') : appendMap f (𝟙 Y) p =
      eqToHom (by rw [h]) ≫ appendMap f (𝟙 Y) p' ≫ eqToHom (by rw [h]) := by
  subst h
  simp

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- Maps of labels in front of a split bystander. -/
theorem merge_appendMap_backTwo {Y : Fin (s + 2) → A} {Z : Fin (s + 1) → A}
    (h : (DiscTuple.merge A s).obj Y = Z) {X X' : Fin r → A} (f : X ⟶ X') :
    (DiscTuple.merge A (s + r)).map (fun i => appendMap f (𝟙 Y) (backTwo s r i)) ≫
        eqToHom (merge_append_backTwo X' h) =
      eqToHom (merge_append_backTwo X h) ≫ fun i => appendMap f (𝟙 Z) (backFirst s r i) := by
  subst h
  refine funext (Fin.cases ?_ (forall_append (fun l => ?_) fun j => ?_))
  · show (appendMap f (𝟙 Y) (back 0) ⊗ₘ appendMap f (𝟙 Y) (back (Fin.succ 0))) ≫ _ =
      _ ≫ appendMap f (𝟙 ((DiscTuple.merge A s).obj Y)) (back 0)
    rw [appendMap_id_back, appendMap_id_back, appendMap_id_back, Functor.eqToHom_proj,
      Functor.eqToHom_proj]
    have key : ∀ {a a' b b' c c' : A} (p : a = a') (q : b = b') (u : a' ⊗ b' = c') (v : a ⊗ b = c)
        (w : c = c'), (eqToHom p ⊗ₘ eqToHom q) ≫ eqToHom u = eqToHom v ≫ eqToHom w := by
      intros
      subst_vars
      simp
    exact key _ _ _ _ _
  · show appendMap f (𝟙 Y) (backTwo s r (front l).succ.succ) ≫ _ =
      _ ≫ appendMap f (𝟙 ((DiscTuple.merge A s).obj Y)) (backFirst s r (front l).succ)
    rw [appendMap_id_congr f (backTwo_front l), appendMap_id_congr f (backFirst_front l),
      (comp_eqToHom_iff _ _ _).1 (appendMap_front f (𝟙 Y) l),
      (comp_eqToHom_iff _ _ _).1 (appendMap_front f (𝟙 ((DiscTuple.merge A s).obj Y)) l)]
    simp only [Category.assoc, Functor.eqToHom_proj, eqToHom_trans, eqToHom_trans_assoc]
    exact eqToHom_sandwich (f l) _ _ _ _ _ _
  · show appendMap f (𝟙 Y) (backTwo s r (back j).succ.succ) ≫ _ =
      _ ≫ appendMap f (𝟙 ((DiscTuple.merge A s).obj Y)) (backFirst s r (back j).succ)
    rw [appendMap_id_congr f (backTwo_back j), appendMap_id_congr f (backFirst_back j),
      appendMap_id_back, appendMap_id_back]
    simp [Functor.eqToHom_proj]
    exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- Maps of labels in front of a forgotten bystander. -/
theorem addUnit_appendMap_backFirst {Y : Fin s → A} {Z : Fin (s + 1) → A}
    (h : (DiscTuple.addUnit A s).obj Y = Z) {X X' : Fin r → A} (f : X ⟶ X') :
    (DiscTuple.addUnit A (s + r)).map (fun i => appendMap f (𝟙 Y) (Equiv.refl _ i)) ≫
        eqToHom (addUnit_append_backFirst X' h) =
      eqToHom (addUnit_append_backFirst X h) ≫ fun i => appendMap f (𝟙 Z) (backFirst s r i) := by
  subst h
  refine funext (Fin.cases ?_ (forall_append (fun l => ?_) fun j => ?_))
  · show 𝟙 (𝟙_ A) ≫ _ = _ ≫ appendMap f (𝟙 ((DiscTuple.addUnit A s).obj Y)) (back 0)
    rw [appendMap_id_back, Functor.eqToHom_proj, Functor.eqToHom_proj]
    exact (Category.id_comp _).trans (eqToHom_trans _ _).symm
  · show appendMap f (𝟙 Y) (front l) ≫ _ =
      _ ≫ appendMap f (𝟙 ((DiscTuple.addUnit A s).obj Y)) (backFirst s r (front l).succ)
    rw [appendMap_id_congr f (backFirst_front l),
      (comp_eqToHom_iff _ _ _).1 (appendMap_front f (𝟙 Y) l),
      (comp_eqToHom_iff _ _ _).1 (appendMap_front f (𝟙 ((DiscTuple.addUnit A s).obj Y)) l)]
    simp only [Category.assoc, Functor.eqToHom_proj, eqToHom_trans, eqToHom_trans_assoc]
    exact eqToHom_sandwich (f l) _ _ _ _ _ _
  · show appendMap f (𝟙 Y) (back j) ≫ _ =
      _ ≫ appendMap f (𝟙 ((DiscTuple.addUnit A s).obj Y)) (backFirst s r (back j).succ)
    rw [appendMap_id_congr f (backFirst_back j), appendMap_id_back, appendMap_id_back]
    simp only [eqToHom_trans]
    refine Eq.trans (congrArg (_ ≫ ·) (Functor.eqToHom_proj
      (addUnit_append_backFirst X' (rfl : _ = (DiscTuple.addUnit A s).obj Y)) (back j).succ)) ?_
    refine Eq.trans (eqToHom_trans _ _) (Eq.symm ((congrArg (· ≫ _) (Functor.eqToHom_proj
      (addUnit_append_backFirst X (rfl : _ = (DiscTuple.addUnit A s).obj Y)) (back j).succ)).trans
        (eqToHom_trans _ _)))

/-- Renumberings pass a splitting of given discs. -/
theorem renumber_finOp_fuse {n a a' b b' : ℕ} {τ : Fin a' ≃ Fin a} {τ' : Fin b' ≃ Fin b}
    {q' : Fin (n + 2) ≃ Fin a} {u' : Fin (n + 2) ≃ Fin a'} {q : Fin (n + 1) ≃ Fin b}
    {u : Fin (n + 1) ≃ Fin b'} {e'' : DiscEmbeddings orientation a'}
    {e' : DiscEmbeddings orientation a} {f : DiscEmbeddings orientation b'}
    {e : DiscEmbeddings orientation b} {X'' : Fin a' → A} {X' : Fin a → A} {Z : Fin b' → A}
    {X : Fin b → A} (hm : e'' = Emb.select τ τ.injective e') (hmX : X'' = X' ∘ τ)
    (hq : numbered q' e' = (DiscConfiguration.pair n).precomp (numbered q e))
    (hqX : (DiscTuple.merge A n).obj (X' ∘ q') = X ∘ q)
    (hu : numbered u' e'' = (DiscConfiguration.pair n).precomp (numbered u f))
    (huX : (DiscTuple.merge A n).obj (X'' ∘ u') = Z ∘ u)
    (hm' : f = Emb.select τ' τ'.injective e) (hmX' : Z = X ∘ τ')
    (h₀ : τ (u' 0) = q' 0) (h₁ : τ (u' (Fin.succ 0)) = q' (Fin.succ 0)) :
    renumber σ τ hm hmX ≪≫ finOp σ (fuseOp σ n) q' q hq hqX =
      finOp σ (fuseOp σ n) u' u hu huX ≪≫ renumber σ τ' hm' hmX' := by
  have hτ : q' = (q'.trans τ.symm).trans τ :=
    Equiv.ext fun i => (τ.apply_symm_apply (q' i)).symm
  have g : numbered ((q'.trans τ.symm).trans τ) e' =
      (DiscConfiguration.pair n).precomp (numbered q e) := hτ ▸ hq
  have gX : (DiscTuple.merge A n).obj (X' ∘ (q'.trans τ.symm).trans τ) = X ∘ q := hτ ▸ hqX
  have A₁ := (congrArg (reindex σ τ hm hmX ≪≫ ·)
    (opAt_congr σ (fuseOp σ n).op hτ rfl hq hqX)).trans
      (reindex_opAt σ (fuseOp σ n).op (q'.trans τ.symm) τ q _ _ g gX)
  have A₂ := opAt_reindex σ (fuseOp σ n).op u' u τ' hu huX hm' hmX'
  have A₃ := opAt_fuse_congr σ (e := e) (e' := e'') (X := X) (X' := X'')
    (p' := u') (p := u.trans τ') (hu.trans (by subst hm'; rfl)) (huX.trans (by subst hmX'; rfl))
    (q' := q'.trans τ.symm) (q := q) (by subst hm; exact g)
    (by subst hmX; exact gX) (τ.symm_apply_eq.2 h₀.symm) (τ.symm_apply_eq.2 h₁.symm)
  rw [atFin_reindex_renumber σ τ hm hmX, atFin_reindex_renumber σ τ' hm' hmX']
  exact conj_trans (A₁.trans (A₃.trans A₂.symm))

/-- Renumberings pass a forgetting. -/
theorem renumber_finOp_unit {n a a' b b' : ℕ} {τ : Fin a' ≃ Fin a} {τ' : Fin b' ≃ Fin b}
    {q' : Fin n ≃ Fin a} {u' : Fin n ≃ Fin a'} {q : Fin (n + 1) ≃ Fin b}
    {u : Fin (n + 1) ≃ Fin b'} {e'' : DiscEmbeddings orientation a'}
    {e' : DiscEmbeddings orientation a} {f : DiscEmbeddings orientation b'}
    {e : DiscEmbeddings orientation b} {X'' : Fin a' → A} {X' : Fin a → A} {Z : Fin b' → A}
    {X : Fin b → A} (hm : e'' = Emb.select τ τ.injective e') (hmX : X'' = X' ∘ τ)
    (hq : numbered q' e' = (DiscConfiguration.drop n).precomp (numbered q e))
    (hqX : (DiscTuple.addUnit A n).obj (X' ∘ q') = X ∘ q)
    (hu : numbered u' e'' = (DiscConfiguration.drop n).precomp (numbered u f))
    (huX : (DiscTuple.addUnit A n).obj (X'' ∘ u') = Z ∘ u)
    (hm' : f = Emb.select τ' τ'.injective e) (hmX' : Z = X ∘ τ') :
    renumber σ τ hm hmX ≪≫ finOp σ (unitOp σ n) q' q hq hqX =
      finOp σ (unitOp σ n) u' u hu huX ≪≫ renumber σ τ' hm' hmX' := by
  have hτ : q' = (q'.trans τ.symm).trans τ :=
    Equiv.ext fun i => (τ.apply_symm_apply (q' i)).symm
  have g : numbered ((q'.trans τ.symm).trans τ) e' =
      (DiscConfiguration.drop n).precomp (numbered q e) := hτ ▸ hq
  have gX : (DiscTuple.addUnit A n).obj (X' ∘ (q'.trans τ.symm).trans τ) = X ∘ q := hτ ▸ hqX
  have A₁ := (congrArg (reindex σ τ hm hmX ≪≫ ·)
    (opAt_congr σ (unitOp σ n).op hτ rfl hq hqX)).trans
      (reindex_opAt σ (unitOp σ n).op (q'.trans τ.symm) τ q _ _ g gX)
  have A₂ := opAt_reindex σ (unitOp σ n).op u' u τ' hu huX hm' hmX'
  have A₃ := opAt_unit_congr σ (e := e) (e' := e'') (X := X) (X' := X'')
    (p' := u') (p := u.trans τ') (hu.trans (by subst hm'; rfl)) (huX.trans (by subst hmX'; rfl))
    (q' := q'.trans τ.symm) (q := q) (by subst hm; exact g)
    (by subst hmX; exact gX)
  rw [atFin_reindex_renumber σ τ hm hmX, atFin_reindex_renumber σ τ' hm' hmX']
  exact conj_trans (A₁.trans (A₃.trans A₂.symm))

/-- Splitting in front is a splitting of the first two discs. -/
theorem trailFuseAt_eq_finOp {m : ℕ} (e : Emb (Fin (m + 1))) (Y : Fin m → A)
    (g : DiscEmbeddings orientation (r + 1)) (X : Fin (r + 2) → A) :
    trailFuseAt σ e Y g X = finOp σ (fuseOp σ (m + r)) (Equiv.refl _) (Equiv.refl _)
      (appendEmb_pair e g) (X' := append (n := r + 2) X Y)
      (X := append (n := r + 1) ((DiscTuple.merge A r).obj X) Y) rfl :=
  atFin_opAt σ (fuseOp σ (m + r)) (appendEmb_pair e g) (append (n := r + 2) X Y)

/-- Forgetting in front is forgetting the first disc. -/
theorem trailUnitAt_eq_finOp {m : ℕ} (e : Emb (Fin (m + 1))) (Y : Fin m → A)
    (g : DiscEmbeddings orientation (r + 1)) (X : Fin r → A) :
    trailUnitAt σ e Y g X = finOp σ (unitOp σ (m + r)) (Equiv.refl _) (Equiv.refl _)
      (appendEmb_drop e g) (X' := append X Y)
      (X := append (n := r + 1) ((DiscTuple.addUnit A r).obj X) Y) rfl :=
  atFin_opAt σ (unitOp σ (m + r)) (appendEmb_drop e g) (append X Y)

variable {Y₂ : Fin (s + 2) → A} {Y₁ : Fin (s + 1) → A} {Y₀ : Fin s → A}

/-- A split bystander, as a transformation. -/
def trailFuseBehind (h₀ : ∀ z, eL.1 (0, z) = eK.1 (0, z))
    (h : Emb.select Fin.succ (Fin.succ_injective _) eL =
      (DiscConfiguration.pair s).precomp (Emb.select Fin.succ (Fin.succ_injective _) eK))
    (hY : (DiscTuple.merge A s).obj Y₂ = Y₁) :
    (trail σ eL Y₂).Transformation (trail σ eK Y₁) :=
  trailTransformation σ
    (fun r g X => (finOp σ (fuseOp σ (s + r)) (backTwo s r) (backFirst s r)
      (numbered_backTwo h₀ h g) (merge_append_backTwo X hY)).hom)
    (fun r g X X' f => finOp_natural σ _ _ _ _ _ _ _ _ (merge_appendMap_backTwo hY f))
    (fun r g g' p X => finOp_transport σ _ _ _ (p.map (trailMap eK r).continuous)
      (p.map (trailMap eL r).continuous) (fun t => numbered_backTwo h₀ h (p t)) _ _ _)
    (fun {r} τ g X => congrArg Iso.hom (renumber_finOp_fuse σ (τ := appendPerm τ)
      (τ' := appendPerm τ)
      ((appendEmb_relabel τ eL g).trans (relabel_precomp_eq_select _ _)) _ _ _ _ _
      ((appendEmb_relabel τ eK g).trans (relabel_precomp_eq_select _ _)) _
      ((congrArg (appendPerm τ) rfl).trans (appendPerm_back τ 0))
      ((congrArg (appendPerm τ) rfl).trans (appendPerm_back τ (Fin.succ 0)))))
    (fun {r} g X => by
      rw [trailFuseAt_eq_finOp, trailFuseAt_eq_finOp]
      exact congrArg Iso.hom (finOp_fuse_fuse σ (R := s + r) (by omega) (by omega) (by omega)
        (by omega) _ _ _ _ _ _ _ _ (d := back 0) (c := back (Fin.succ 0)) (a := front 0)
        (b := front (Fin.succ 0))
        rfl rfl rfl rfl (backFirst_front (s := s) (r := r + 2) 0).symm
        (backFirst_front (s := s) (r := r + 2) (Fin.succ 0)).symm
        (backTwo_front (s := s) (r := r + 2) 0)
        (backTwo_front (s := s) (r := r + 2) (Fin.succ 0))))
    (fun {r} g X => by
      rw [trailUnitAt_eq_finOp, trailUnitAt_eq_finOp]
      exact (congrArg Iso.hom (finOp_fuse_unit σ (R := s + r) rfl (by omega) (by omega)
        (by omega) _ _ _ _ _ _ _ _ (a := back 0) (b := back (Fin.succ 0)) rfl rfl rfl rfl)).symm)

/-- A forgotten bystander, as a transformation. -/
def trailUnitBehind (h₀ : ∀ z, eL'.1 (0, z) = eK.1 (0, z))
    (h : Emb.select Fin.succ (Fin.succ_injective _) eL' =
      (DiscConfiguration.drop s).precomp (Emb.select Fin.succ (Fin.succ_injective _) eK))
    (hY : (DiscTuple.addUnit A s).obj Y₀ = Y₁) :
    (trail σ eL' Y₀).Transformation (trail σ eK Y₁) :=
  trailTransformation σ
    (fun r g X => (finOp σ (unitOp σ (s + r)) (Equiv.refl _) (backFirst s r)
      (numbered_backFirst h₀ h g) (addUnit_append_backFirst X hY)).hom)
    (fun r g X X' f => finOp_natural σ _ _ _ _ _ _ _ _ (addUnit_appendMap_backFirst hY f))
    (fun r g g' p X => finOp_transport σ _ _ _ (p.map (trailMap eK r).continuous)
      (p.map (trailMap eL' r).continuous) (fun t => numbered_backFirst h₀ h (p t)) _ _ _)
    (fun {r} τ g X => congrArg Iso.hom (renumber_finOp_unit σ (τ := appendPerm τ)
      (τ' := appendPerm τ) ((appendEmb_relabel τ eL' g).trans (relabel_precomp_eq_select _ _))
      _ _ _ _ _ ((appendEmb_relabel τ eK g).trans (relabel_precomp_eq_select _ _)) _))
    (fun {r} g X => by
      rw [trailFuseAt_eq_finOp, trailFuseAt_eq_finOp]
      exact congrArg Iso.hom (finOp_fuse_unit σ (R := s + r) rfl (by omega) (by omega)
        (by omega) _ _ _ _ _ _ _ _ (a := front 0)
        (b := front (Fin.succ 0))
        (backFirst_front (s := s) (r := r + 2) 0).symm
        (backFirst_front (s := s) (r := r + 2) (Fin.succ 0)).symm rfl rfl))
    (fun {r} g X => by
      rw [trailUnitAt_eq_finOp, trailUnitAt_eq_finOp]
      exact congrArg Iso.hom (finOp_unit_unit σ (R := s + r) rfl (by omega) rfl (by omega)
        _ _ _ _ _ _ _ _ (fun h => by
          have h' : back (n := r + 1) (0 : Fin (s + 1)) = front (0 : Fin (r + 1)) := h
          exact Sum.inr_ne_inl ((appendEquiv (s + 1) (r + 1)).injective
            (a₁ := Sum.inr 0) (a₂ := Sum.inl 0) h'))))

end FactorizationHomology.Bridge.HalfPlane

end
