/-
The generators after the identity are the values at the generators.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.AtomSquares

/-!
# Generators after the identity

The comparisons for renumbering, splitting and forgetting after morphisms give at the identity
the values at these generators.

## Main results

* `FactorizationHomology.Bridge.HalfPlane.atId_inertPost`, `atId_pairPost`, `atId_dropPost`: the
  three normalisations.
* `HalfPlane.reindex_wholeAt_eq`: routes to the value at a whole disc agree.
-/

open CategoryTheory Limits MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u

variable {l l' m n r s : ℕ}

/-- The identity has the whole disc in every target. -/
theorem numbered_idDiscs (j : Fin n) : numbered (idNumbering j) (idDiscs j) = whole :=
  Emb.ext' fun i z => by
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    rfl

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  (σ : DiscCocone k A A orientation) (ψ : σ.oneDisc whole ≅ 𝟭 A)

section Whole

variable {K K' L : Type} [TopologicalSpace K] [DiscreteTopology K] [Finite K]
  [TopologicalSpace K'] [DiscreteTopology K'] [Finite K']
  [TopologicalSpace L] [DiscreteTopology L] [Finite L]

/-- The value at a whole disc does not see bijections of indices. -/
theorem reindex_wholeAt (v : L ≃ K) {e : Emb K} {e' : Emb L} {X : K → A} {X' : L → A}
    (he : e' = Emb.select v v.injective e) (hX : X' = X ∘ v) (q' : Fin 1 ≃ L) (q : Fin 1 ≃ K)
    (hq' : numbered q' e' = whole) (hq : numbered q e = whole) (w : X' (q' 0) = X (q 0)) :
    reindex σ v he hX ≪≫ wholeAt σ ψ q e hq X = wholeAt σ ψ q' e' hq' X' ≪≫ eqToIso w := by
  obtain rfl : q = q'.trans v := Equiv.ext fun i => q.symm.injective (Subsingleton.elim _ _)
  subst he hX
  have key := atNumbering_reindex σ v q' (rfl : Emb.select v v.injective e = _)
    (rfl : X ∘ v = _)
  have h₁ : ∀ {a b : A} {Z : Fin 1 → A} {d d' : DiscEmbeddings orientation 1}
      (α : σ.value.obj d Z ≅ a) (β : σ.value.obj d' Z ≅ b) (R : a ≅ b) (hd : d = d')
      (hw : d = whole) (hw' : d' = whole),
      α ≪≫ R = σ.value.cast hd rfl ≪≫ β →
      R ≪≫ (β.symm ≪≫ σ.value.cast hw' rfl ≪≫ wholeIso σ ψ Z) =
        (α.symm ≪≫ σ.value.cast hw rfl ≪≫ wholeIso σ ψ Z) ≪≫ Iso.refl _ := by
    intro a b Z d d' α β R hd hw hw' h
    subst hd hw
    obtain rfl : R = α.symm ≪≫ σ.value.cast rfl rfl ≪≫ β := by rw [← h]; simp
    simp [σ.cast_refl]
  exact h₁ _ _ _ _ hq' hq key

/-- Two routes to the value at a whole disc agree. -/
theorem reindex_wholeAt_eq (v : L ≃ K) (v' : L ≃ K') {e : Emb K} {e' : Emb K'} {eL : Emb L}
    {X : K → A} {X' : K' → A} {XL : L → A}
    (he : eL = Emb.select v v.injective e) (hX : XL = X ∘ v)
    (he' : eL = Emb.select v' v'.injective e') (hX' : XL = X' ∘ v') (q : Fin 1 ≃ K)
    (q' : Fin 1 ≃ K') (hq : numbered q e = whole) (hq' : numbered q' e' = whole) {P : A}
    (w : X (q 0) = P) (w' : X' (q' 0) = P) :
    reindex σ v he hX ≪≫ wholeAt σ ψ q e hq X ≪≫ eqToIso w =
      reindex σ v' he' hX' ≪≫ wholeAt σ ψ q' e' hq' X' ≪≫ eqToIso w' := by
  have hL : numbered (q.trans v.symm) eL = whole := by
    rw [← hq, he]
    exact Emb.ext' fun i z => congrArg (fun j => e.1 (j, z)) (v.apply_symm_apply (q i))
  have hv : q'.symm (v' (v.symm (q 0))) = 0 := Subsingleton.elim _ _
  have w₁ : XL ((q.trans v.symm) 0) = X (q 0) :=
    (congrFun hX _).trans (congrArg X (v.apply_symm_apply _))
  have w₂ : XL ((q.trans v.symm) 0) = X' (q' 0) :=
    (congrFun hX' _).trans (congrArg X' (q'.symm_apply_eq.1 hv))
  rw [← Iso.trans_assoc, reindex_wholeAt σ ψ v he hX _ q hL hq w₁, ← Iso.trans_assoc,
    reindex_wholeAt σ ψ v' he' hX' _ q' hL hq' w₂]
  simp only [Iso.trans_assoc, eqToIso_trans]

end Whole

/-- The value at the identity is the value at the whole disc. -/
theorem idCell_atWhole (X : Fin n → A) (j : Fin n) :
    idCell σ (atWhole σ ψ) X j =
      wholeAt σ ψ (idNumbering j) (idDiscs j) (numbered_idDiscs j) (fun i => X i.1) := by
  have key : ∀ {d : DiscEmbeddings orientation 1} (hd : d = whole) {Z : Fin 1 → A} {W : A}
      (hW : Z 0 = W) (hZ : Z = (DiscTuple.update (fun _ => 𝟙_ A) 0).obj W),
      σ.value.cast rfl hZ ≪≫ (atWhole σ ψ d).app W =
        σ.value.cast hd rfl ≪≫ wholeIso σ ψ Z ≪≫ eqToIso hW := by
    intro d hd Z W hW hZ
    subst hd hW
    rw [atWhole_whole]
    simp [wholeIso, σ.cast_refl]
  refine (congrArg ((atNumbering σ (idNumbering j) (idDiscs j) _).symm ≪≫ ·)
    (key (numbered_idDiscs j) (W := X j) rfl (idLabel_eq X j))).trans ?_
  exact congrArg (_ ≪≫ _ ≪≫ ·) (Iso.trans_refl _)

/-- Equal morphisms have the same discs up to the names of their sources. -/
theorem disc_select_of_eq {f f' : Mor l n} (e : f = f') (y : Fin n)
    (u : Fibre f.index y ≃ Fibre f'.index y) (hu : ∀ i, (u i).1 = i.1) :
    f.2 y = Emb.select u u.injective (f'.2 y) := by
  subst e
  obtain rfl : u = Equiv.refl _ := Equiv.ext fun i => Subtype.ext (hu i)
  exact Emb.ext' fun _ _ => rfl

/-- The sources in a target of the identity before and after a morphism. -/
def idSwap (a : Mor m n) (y : Fin n) :
    Fibre (fun i => (some i).bind a.index) y ≃ Fibre (fun i => (a.index i).bind some) y :=
  Equiv.subtypeEquivRight fun i => by simp [Option.bind_some, Option.bind_fun_some]

/-- The discs of the identity after and before a morphism. -/
theorem postAt_idDiscs (a : Mor m n) (y : Fin n) :
    postAt a some y idDiscs = Emb.select (idSwap a y) (idSwap a y).injective
      (compAt a some y idDiscs) :=
  disc_select_of_eq ((Mor.id_comp a).trans (Mor.comp_id a).symm) y (idSwap a y) fun _ => rfl

variable {σ ψ} in
/-- The normalisation at the identity is checked target by target. -/
theorem atId_of_app {a : Mor m n} {La : (Fin m → A) ⥤ (Fin n → A)} {θ : PostIso σ a La}
    {γ : PreIso σ a La}
    (h : ∀ (X : Fin m → A) (y : Fin n), (postApp θ (Mor.id m)).app X y ≫
        La.map ((idAt σ ψ m).hom.app X) y =
      (reindex σ (idSwap a y) (X := fun i => X i.1) (X' := fun i => X i.1)
          (postAt_idDiscs a y) rfl).hom ≫
        (preApp γ (Mor.id n)).app X y ≫ (idCell σ (atWhole σ ψ) (La.obj X) y).hom)
    (X : Fin m → A) :
    (postApp θ (Mor.id m)).app X ≫ La.map ((idAt σ ψ m).hom.app X) =
      (valCast σ (Mor.id_comp a)).app X ≫ (genAt σ ψ γ).hom.app X := by
  funext y
  refine (h X y).trans ?_
  have hc : (valCast σ (Mor.id_comp a)).app X y ≫ (valCast σ (Mor.comp_id a).symm).app X y =
      (reindex σ (idSwap a y) (X := fun i => X i.1) (X' := fun i => X i.1)
        (postAt_idDiscs a y) rfl).hom :=
    (congrFun (valCast_trans σ (Mor.id_comp a) (Mor.comp_id a).symm X) y).trans
      (valCast_app σ ((Mor.id_comp a).trans (Mor.comp_id a).symm) X y (idSwap a y) (fun _ => rfl)
        (postAt_idDiscs a y) rfl)
  show _ = _ ≫ (valCast σ (Mor.comp_id a).symm).app X y ≫ (preApp γ (Mor.id n)).app X y ≫
    (idCell σ (atWhole σ ψ) (La.obj X) y).hom ≫ 𝟙 _
  exact (congrArg (· ≫ _) hc.symm).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ _ ≫ _ ≫ ·) (Category.comp_id _).symm))

/-- A kept target of a generator at the identity. -/
theorem reindex_idCell {L : Type} [TopologicalSpace L] [DiscreteTopology L] [Finite L]
    (j : Fin m) (y : Fin n) (v : L ≃ Fibre (some : Fin m → Option (Fin m)) j)
    (v' : L ≃ Fibre (some : Fin n → Option (Fin n)) y) {eL : Emb L} {XL : L → A}
    (X : Fin m → A) (X' : Fin n → A) (he : eL = Emb.select v v.injective (idDiscs j))
    (hX : XL = (fun i => X i.1) ∘ v) (he' : eL = Emb.select v' v'.injective (idDiscs y))
    (hX' : XL = (fun i => X' i.1) ∘ v') (w : X j = X' y) :
    reindex σ v he hX ≪≫ idCell σ (atWhole σ ψ) X j ≪≫ eqToIso w =
      reindex σ v' he' hX' ≪≫ idCell σ (atWhole σ ψ) X' y := by
  rw [idCell_atWhole, idCell_atWhole]
  exact (reindex_wholeAt_eq σ ψ v v' he hX he' hX' (idNumbering j) (idNumbering y) _ _ w rfl).trans
    (congrArg (_ ≪≫ ·) (Iso.trans_refl _))

/-- Renumbering after the identity. -/
theorem atId_inertPost (p : Fin m → Option (Fin n)) (hp : Mor.IsInert p) (X : Fin m → A) :
    (postApp (inertPost σ p hp) (Mor.id m)).app X ≫
        (inertLabel p hp).map ((idAt σ ψ m).hom.app X) =
      (valCast σ (Mor.id_comp (Mor.inert p hp))).app X ≫ (inertAt σ ψ p hp).hom.app X :=
  atId_of_app (ψ := ψ) (θ := inertPost σ p hp) (γ := fun _ => inertIso σ p hp)
    (fun X y => congrArg Iso.hom
    ((congrArg (keepCell σ (keepsAt_inert p hp y) some idDiscs X ≪≫ ·)
        (Iso.trans_refl _).symm).trans
      (((reindex_idCell σ ψ (source p hp y) y (keepEquiv some (keepsAt_inert p hp y))
          ((idSwap (Mor.inert p hp) y).trans (inertEquiv p hp some y)) X ((inertLabel p hp).obj X)
          (postAt_keep some (keepsAt_inert p hp y) idDiscs) rfl
          ((postAt_idDiscs (Mor.inert p hp) y).trans (congrArg (Emb.select _
            (idSwap (Mor.inert p hp) y).injective) (compAt_inert p hp some y idDiscs)))
          (funext fun i => congrFun (inertLabel_eq p hp some y X)
            (idSwap (Mor.inert p hp) y i)) rfl).trans
        (congrArg (· ≪≫ _) (reindex_trans σ _ _ (postAt_idDiscs (Mor.inert p hp) y) rfl
          (compAt_inert p hp some y idDiscs) (inertLabel_eq p hp some y X)).symm)).trans
        (Iso.trans_assoc _ _ _)))) X

/-- The values at whole discs do not depend on the numbering. -/
theorem wholeAt_congr {K : Type} [TopologicalSpace K] [DiscreteTopology K] [Finite K]
    (q q' : Fin 1 ≃ K) {e : Emb K} (he : numbered q e = whole) (he' : numbered q' e = whole)
    (X : K → A) {P : A} (w : X (q 0) = P) (w' : X (q' 0) = P) :
    wholeAt σ ψ q e he X ≪≫ eqToIso w = wholeAt σ ψ q' e he' X ≪≫ eqToIso w' := by
  obtain rfl : q = q' := Equiv.ext fun i => q'.symm.injective (Subsingleton.elim _ _)
  rfl

/-- No disc is the forgetting of a whole one. -/
theorem unitValue_eq {K M : Type} [TopologicalSpace K] [DiscreteTopology K] [Finite K] [IsEmpty K]
    [TopologicalSpace M] [DiscreteTopology M] [Finite M] (q : Fin 0 ≃ K) (p : Fin 1 ≃ M)
    (e : Emb K) {eM : Emb M} (heM : numbered p eM = whole) (X : K → A) {W : M → A}
    (he : numbered q e = (DiscConfiguration.drop 0).precomp (numbered p eM))
    (hX : (DiscTuple.addUnit A 0).obj (X ∘ q) = W ∘ p) (hW : W (p 0) = 𝟙_ A) :
    unitValue σ ψ e X =
      opAt σ (unitOp σ 0).op q p he hX ≪≫ wholeAt σ ψ p eM heM W ≪≫ eqToIso hW := by
  obtain rfl : q = Equiv.equivOfIsEmpty (Fin 0) K := Equiv.ext fun i => i.elim0
  have key : ∀ {d : DiscEmbeddings orientation 1} (hd : d = whole)
      {d₀ : DiscEmbeddings orientation 0} (h₀ : d₀ = (DiscConfiguration.drop 0).precomp whole)
      (h : d₀ = (DiscConfiguration.drop 0).precomp d) {Z : Fin 0 → A} {V : Fin 1 → A}
      (hV : (DiscTuple.addUnit A 0).obj Z = V) (hV0 : V 0 = 𝟙_ A) {aK aM : A}
      (α : σ.value.obj d₀ Z ≅ aK) (β : σ.value.obj d V ≅ aM),
      α.symm ≪≫ σ.value.cast h₀ rfl ≪≫ DiscValue.unitAt σ.unit whole Z ≪≫
          wholeIso σ ψ ((DiscTuple.addUnit A 0).obj Z) =
        (α.symm ≪≫ σ.value.cast h rfl ≪≫ (unitOp σ 0).op.app d Z ≪≫ σ.value.cast rfl hV ≪≫ β) ≪≫
          (β.symm ≪≫ σ.value.cast hd rfl ≪≫ wholeIso σ ψ V) ≪≫ eqToIso hV0 := by
    intro d hd d₀ h₀ h Z V hV hV0 aK aM α β
    subst hd hV
    have fin : ∀ {a a' b c u u' : A} (α : a ≅ u) (C : a ≅ a') (F : a' ≅ b) (β : b ≅ u')
        (W : b ≅ c), α.symm ≪≫ C ≪≫ F ≪≫ W =
          (α.symm ≪≫ C ≪≫ F ≪≫ Iso.refl b ≪≫ β) ≪≫ (β.symm ≪≫ Iso.refl b ≪≫ W) ≪≫ Iso.refl c := by
      intros
      refine Iso.ext ?_
      simp
    rw [σ.cast_refl (rfl : whole = whole) rfl]
    exact fin (c := (DiscTuple.addUnit A 0).obj Z 0) α (σ.value.cast h rfl)
      (DiscValue.unitAt σ.unit whole Z) β (wholeIso σ ψ _)
  exact key heM (noDisc_eq _ e) he hX hW _ _

variable {r : ℕ}

/-- The value at forgetting is that of the action of forgetting. -/
theorem genAt_dropIso :
    genAt σ ψ (b := dropMor r) (Lb := DiscTuple.addUnit A r) (fun _ => dropIso σ r) =
    dropAt σ ψ r :=
  rfl

/-- Forgetting after the identity. -/
theorem atId_dropPost (X : Fin r → A) :
    (postApp (dropPost σ ψ (r := r)) (Mor.id r)).app X ≫
        (DiscTuple.addUnit A r).map ((idAt σ ψ r).hom.app X) =
      (valCast σ (Mor.id_comp (dropMor r))).app X ≫ (dropAt σ ψ r).hom.app X :=
  (atId_of_app (ψ := ψ) (θ := dropPost σ ψ r) (γ := fun _ => dropIso σ r) (fun X y => by
    induction y using Fin.cases with
    | zero =>
      have : IsEmpty {j : Fin r // (some j.succ : Option (Fin (r + 1))) = some 0} :=
        ⟨fun j => Fin.succ_ne_zero _ (Option.some_injective _ j.2)⟩
      let ν := Equiv.equivOfIsEmpty (Fin 0)
        {j : Fin r // (some j.succ : Option (Fin (r + 1))) = some 0}
      have := isEmpty_fibre_drop r (some : Fin r → Option (Fin r))
      have := (idSwap (dropMor r) 0).symm.isEmpty
      let W := (DiscTuple.addUnit A r).obj X
      show (unitValue σ ψ (postAt (dropMor r) some 0 idDiscs)
        (fun i : Fibre (fun i => (some i : Option (Fin r)).bind (dropMor r).index) 0 =>
          X i.1)).hom ≫ 𝟙 _ = _ ≫ (dropCell σ r some 0 idDiscs X).hom ≫ _
      rw [Category.comp_id, dropCell_pos σ r some 0 rfl ν, idCell_atWhole]
      have hp : numbered (firstNumbering r some 0 rfl ν) (idDiscs 0) = whole :=
        Emb.ext' fun i z => by obtain rfl := Subsingleton.elim (α := Fin 1) i 0; rfl
      have h₁ := unitValue_eq σ ψ (dropNumbering r some 0 ν) (firstNumbering r some 0 rfl ν)
        (compAt (dropMor r) some 0 idDiscs) hp (fun i => X i.1)
        (W := fun i => W i.1) (compAt_drop r some 0 rfl ν idDiscs)
        (dropLabel_eq r some 0 rfl ν X) rfl
      have h₂ := (wholeAt_congr σ ψ (firstNumbering r some 0 rfl ν) (idNumbering 0) hp
        (numbered_idDiscs 0) (fun i => W i.1) (P := 𝟙_ A) rfl rfl).trans (Iso.trans_refl _)
      exact (congrArg Iso.hom (unitValue_reindex σ ψ (idSwap (dropMor r) 0)
        (postAt_idDiscs (dropMor r) 0) (X := fun i => X i.1) (X' := fun i => X i.1) rfl).symm).trans
          (congrArg (fun i => _ ≫ Iso.hom i) (h₁.trans (congrArg (_ ≪≫ ·) h₂)))
    | succ x =>
      have hx : ¬ (some 0 : Option (Fin (r + 1))) = some x.succ := fun h =>
        Fin.succ_ne_zero x (Option.some_injective _ h).symm
      show (keepCell σ (keepsAt_drop r x) some idDiscs X).hom ≫ _ =
        _ ≫ (dropCell σ r some x.succ idDiscs X).hom ≫ _
      rw [dropCell_neg σ r some x.succ hx]
      exact congrArg Iso.hom
        ((congrArg (keepCell σ (keepsAt_drop r x) some idDiscs X ≪≫ ·)
            (Iso.trans_refl _).symm).trans
          (((reindex_idCell σ ψ x x.succ (keepEquiv some (keepsAt_drop r x))
              ((idSwap (dropMor r) x.succ).trans (dropEquiv r some x.succ hx)) X _
              (postAt_keep some (keepsAt_drop r x) idDiscs) rfl
              ((postAt_idDiscs (dropMor r) x.succ).trans (congrArg (Emb.select _
                (idSwap (dropMor r) x.succ).injective)
                  (compAt_drop_of_ne r some x.succ hx idDiscs)))
              (funext fun i => congrFun (dropLabel_eq_of_ne r some x.succ hx X)
                (idSwap (dropMor r) x.succ i)) rfl).trans
            (congrArg (· ≪≫ _) (reindex_trans σ _ _ (postAt_idDiscs (dropMor r) x.succ) rfl
              (compAt_drop_of_ne r some x.succ hx idDiscs)
              (dropLabel_eq_of_ne r some x.succ hx X)).symm)).trans
                (Iso.trans_assoc _ _ _)))) X).trans
    (congrArg (fun e => _ ≫ e.hom.app X) (genAt_dropIso σ ψ))

variable [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]

omit [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
/-- The value at splitting is that of the action of splitting. -/
theorem genAt_pairIso :
    genAt σ ψ (b := pairMor r) (Lb := DiscTuple.merge A r) (fun _ => pairIso σ r) =
    mergeAt σ ψ r :=
  rfl

/-- Splitting after the identity. -/
theorem atId_pairPost (X : Fin (r + 2) → A) :
    (postApp (pairPost σ ψ (r := r)) (Mor.id (r + 2))).app X ≫
        (DiscTuple.merge A r).map ((idAt σ ψ (r + 2)).hom.app X) =
      (valCast σ (Mor.id_comp (pairMor r))).app X ≫ (mergeAt σ ψ r).hom.app X :=
  (atId_of_app (ψ := ψ) (θ := pairPost σ ψ r) (γ := fun _ => pairIso σ r) (fun X y => by
    induction y using Fin.cases with
    | zero =>
      have : IsEmpty {j : Fin r // (some j.succ : Option (Fin (r + 1))) = some 0} :=
        ⟨fun j => Fin.succ_ne_zero _ (Option.some_injective _ j.2)⟩
      let ν := Equiv.equivOfIsEmpty (Fin 0)
        {j : Fin r // (some j.succ : Option (Fin (r + 1))) = some 0}
      let u := idSwap (pairMor r) 0
      let q₀ := idNumbering (0 : Fin (r + 2))
      let q₁ := idNumbering (Fin.succ 0 : Fin (r + 2))
      let P := besideNumbering (n₀ := 1) (n₁ := 1) (splitEquiv r (some : Fin (r + 2) → _)) q₀ q₁
      let p := firstNumbering r some 0 rfl ν
      have hP : P.trans u = pairNumbering r some 0 rfl ν := Equiv.ext fun i => by
        refine Fin.cases ?_ (fun i => ?_) i
        · exact Subtype.ext rfl
        · obtain rfl := Subsingleton.elim i (0 : Fin 1)
          exact Subtype.ext rfl
      have he : numbered P (postAt (pairMor r) some 0 idDiscs) =
          (DiscConfiguration.pair 0).precomp (numbered p (idDiscs 0)) :=
        ((congrArg (numbered P) (postAt_idDiscs (pairMor r) 0)).trans
          (congrArg (fun N => numbered N (compAt (pairMor r) some 0 idDiscs)) hP)).trans
          (compAt_pair r some 0 rfl ν idDiscs)
      have hXW : (DiscTuple.merge A 0).obj ((fun i => X i.1) ∘ P) =
          (fun i => (DiscTuple.merge A r).obj X i.1) ∘ p :=
        funext fun i => by obtain rfl := Subsingleton.elim (α := Fin 1) i 0; rfl
      have hp : numbered p (idDiscs 0) = whole :=
        Emb.ext' fun i z => by obtain rfl := Subsingleton.elim (α := Fin 1) i 0; rfl
      show (splitCell σ ψ some idDiscs X).hom ≫ ((idCell σ (atWhole σ ψ) X 0).hom ⊗ₘ
        (idCell σ (atWhole σ ψ) X (Fin.succ 0)).hom) = _ ≫ (pairCell σ r some 0 idDiscs X).hom ≫ _
      rw [pairCell_pos σ r some 0 rfl ν, idCell_atWhole, idCell_atWhole, idCell_atWhole]
      have h₁ := besideValue_whole σ ψ (isBeside_split r some idDiscs) (X := fun i => X i.1)
        (X₀ := fun i => X i.1) (X₁ := fun i => X i.1) (fun _ => rfl) (fun _ => rfl) q₀ q₁
        (numbered_idDiscs 0) (numbered_idDiscs (Fin.succ 0)) p hp he hXW rfl
      have h₂ := opAt_fuse_reindex σ (uL := u) (uR := Equiv.refl _) (p' := P) (p := p)
        (q' := pairNumbering r some 0 rfl ν) (q := p)
        (congrArg (fun N => N 0) hP) (congrArg (fun N => N (Fin.succ 0)) hP) he hXW
        (compAt_pair r some 0 rfl ν idDiscs) (pairLabel_eq r some 0 rfl ν X)
        (postAt_idDiscs (pairMor r) 0) rfl rfl rfl
      replace h₂ := ((congrArg (_ ≪≫ ·) (reindex_refl σ _ _)).trans (Iso.trans_refl _)).symm.trans
        h₂
      have h₃ := wholeAt_congr σ ψ p (idNumbering 0) hp (numbered_idDiscs 0)
        (fun i => (DiscTuple.merge A r).obj X i.1) (P := X 0 ⊗ X (Fin.succ 0)) rfl rfl
      have fin : ∀ {B B' C P Q U U₀ U₁ : A} (S : B ≅ U₀ ⊗ U₁) (O : B ≅ C) (R : B ≅ B')
          (O' : B' ≅ C) (W W' : C ≅ U) (E : U ≅ P ⊗ Q) (α : U₀ ≅ P) (β : U₁ ≅ Q),
          S = O ≪≫ W ≪≫ E ≪≫ (α.symm ⊗ᵢ β.symm) → O = R ≪≫ O' → W ≪≫ E = W' ≪≫ E →
          S.hom ≫ (α.hom ⊗ₘ β.hom) = R.hom ≫ O'.hom ≫ W'.hom ≫ E.hom := by
        intro B B' C P Q U U₀ U₁ S O R O' W W' E α β hS hO hW
        subst hS hO
        have hW' := congrArg Iso.hom hW
        simp only [Iso.trans_hom] at hW'
        simp [tensorHom_comp_tensorHom, hW']
      exact (fin _ _ _ _ _ _ _ _ _ h₁ h₂ h₃).trans
        (congrArg (_ ≫ _ ≫ ·) (Category.comp_id _))
    | succ x =>
      have hx : ¬ (some 0 : Option (Fin (r + 1))) = some x.succ := fun h =>
        Fin.succ_ne_zero x (Option.some_injective _ h).symm
      show (keepCell σ (keepsAt_pair r x) some idDiscs X).hom ≫ _ =
        _ ≫ (pairCell σ r some x.succ idDiscs X).hom ≫ _
      rw [pairCell_neg σ r some x.succ hx]
      exact congrArg Iso.hom
        ((congrArg (keepCell σ (keepsAt_pair r x) some idDiscs X ≪≫ ·)
            (Iso.trans_refl _).symm).trans
          (((reindex_idCell σ ψ x.succ.succ x.succ (keepEquiv some (keepsAt_pair r x))
              ((idSwap (pairMor r) x.succ).trans (pairEquiv r some x.succ hx)) X _
              (postAt_keep some (keepsAt_pair r x) idDiscs) rfl
              ((postAt_idDiscs (pairMor r) x.succ).trans (congrArg (Emb.select _
                (idSwap (pairMor r) x.succ).injective)
                  (compAt_pair_of_ne r some x.succ hx idDiscs)))
              (funext fun i => congrFun (pairLabel_eq_of_ne r some x.succ hx X)
                (idSwap (pairMor r) x.succ i)) rfl).trans
            (congrArg (· ≪≫ _) (reindex_trans σ _ _ (postAt_idDiscs (pairMor r) x.succ) rfl
              (compAt_pair_of_ne r some x.succ hx idDiscs)
              (pairLabel_eq_of_ne r some x.succ hx X)).symm)).trans
                (Iso.trans_assoc _ _ _)))) X).trans
    (congrArg (fun e => _ ≫ e.hom.app X) (genAt_pairIso σ ψ))

end FactorizationHomology.Bridge.HalfPlane

end
