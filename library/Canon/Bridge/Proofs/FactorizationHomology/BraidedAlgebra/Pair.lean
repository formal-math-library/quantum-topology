/-
A family in each half.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Halves

/-!
# Two families in the two halves

For a family in the right half, the families substituted in the left half form a cocone which at
the whole disc is tensoring with the value of the family.  So the value of two families, one in
each half, is the tensor product of their values, compatibly with all the operations on either.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.pairAt`: the comparison.

## Main results

* `HalfPlane.pairAt_natural`, `pairAt_natural_behind`: it is natural in the labels.
* `HalfPlane.pairAt_transport`, `pairAt_transport_behind`, `pairAt_move`, `pairAt_move_behind`,
  `pairAt_fuse`, `pairAt_fuse_behind`, `pairAt_unit`, `pairAt_unit_behind`: it follows isotopies,
  renumberings, splittings and forgettings in each half.
-/

open CategoryTheory Limits MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  (σ : DiscCocone k A A orientation) (ψ : σ.oneDisc whole ≅ 𝟭 A)

omit [BalancedBraided A] [Linear k A] [MonoidalPreadditive A] [Preadditive A] in
/-- Tensoring on the right preserves colimits, by the braiding. -/
instance preservesColimits_tensorRight (Z : A) :
    PreservesColimitsOfSize.{v, v} (tensorRight Z) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Z)

omit [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
/-- Values moved along an equality, under maps of labels. -/
theorem cast_map {r : ℕ} {e e' : DiscEmbeddings orientation r} (h : e = e') {Z Z' : Fin r → A}
    (g : Z ⟶ Z') :
    ((σ.value r).obj ⟨e⟩).map g ≫ (σ.value.cast h (rfl : Z' = Z')).hom =
      (σ.value.cast h (rfl : Z = Z)).hom ≫ ((σ.value r).obj ⟨e'⟩).map g := by
  subst h
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- At the whole disc a family in the right half tensors with its value. -/
def pairWhole {m : ℕ} (f : Emb (Fin m)) (Y : Fin m → A) :
    (trail σ (rightHalf m f) Y).oneDisc whole ≅
      (σ.postcomp (tensorRight (σ.value.obj f Y))).oneDisc whole :=
  NatIso.ofComponents
    (fun y => σ.value.cast (appendEmb_whole (rightHalf m f)) rfl ≪≫
      besideIso σ ψ (unitTuple y) f Y ≪≫
        whiskerRightIso (eqToIso (unitTuple_zero y) ≪≫ (ψ.app y).symm) (σ.value.obj f Y))
    fun {y y'} l => by
      have h₀ : (DiscTuple.update (fun _ : Fin 1 => 𝟙_ A) 0).map l 0 ≫
          eqToHom (unitTuple_zero y') = eqToHom (unitTuple_zero y) ≫ l := by
        simp [DiscTuple.update]
        exact congrArg (eqToHom _ ≫ ·) ((congrArg (l ≫ ·) (eqToHom_trans _ _)).trans
          (Category.comp_id l))
      have key : ∀ {a a' b b' W c c' d d' e e' : A} (M : a ⟶ a') (p : a ≅ b) (p' : a' ≅ b')
          (n : b ⟶ b') (u : b ≅ c ⊗ W) (u' : b' ≅ c' ⊗ W) (g : c ⟶ c') (q : c ≅ d) (q' : c' ≅ d')
          (h : d ⟶ d') (t : e ≅ d) (t' : e' ≅ d') (l : e ⟶ e'),
          M ≫ p'.hom = p.hom ≫ n → n ≫ u'.hom = u.hom ≫ (g ⊗ₘ 𝟙 W) →
          g ≫ q'.hom = q.hom ≫ h → l ≫ t'.hom = t.hom ≫ h →
          M ≫ (p' ≪≫ u' ≪≫ whiskerRightIso (q' ≪≫ t'.symm) W).hom =
            (p ≪≫ u ≪≫ whiskerRightIso (q ≪≫ t.symm) W).hom ≫ l ▷ W := by
        intro a a' b b' W c c' d d' e e' M p p' n u u' g q q' h t t' l hm hn hg hl
        have hl' : t.inv ≫ l = h ≫ t'.inv := by
          rw [Iso.eq_comp_inv, Category.assoc, hl, Iso.inv_hom_id_assoc]
        simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
        rw [reassoc_of% hm, reassoc_of% hn, tensorHom_id]
        simp only [← comp_whiskerRight, Category.assoc]
        rw [reassoc_of% hg, hl']
      exact key _ _ _ _ _ _ _ _ _ _ _ _ _ (cast_map σ (appendEmb_whole (rightHalf m f)) _)
        ((besideIso_natural σ ψ ((DiscTuple.update (fun _ : Fin 1 => 𝟙_ A) 0).map l) f (𝟙 Y)).trans
          (congrArg (fun z => _ ≫ (_ ⊗ₘ z)) (CategoryTheory.Functor.map_id _ _))) h₀
        (ψ.hom.naturality l)

/-- The cocone of families in the left half is tensoring with the family in the right one. -/
def pairHom {m : ℕ} (f : Emb (Fin m)) (Y : Fin m → A) :
    (trail σ (rightHalf m f) Y).Hom (σ.postcomp (tensorRight (σ.value.obj f Y))) :=
  homOfWhole (pairWhole σ ψ f Y)

/-- The value of two families, one in each half, is the tensor product of their values. -/
def pairAt {m r : ℕ} (f : Emb (Fin m)) (Y : Fin m → A) (g : Emb (Fin r)) (X : Fin r → A) :
    σ.value.obj (trailMap (rightHalf m f) r g) (append X Y) ≅
      σ.value.obj g X ⊗ σ.value.obj f Y :=
  (((pairHom σ ψ f Y).iso r).app ⟨g⟩).app X

variable {m r : ℕ} (f : Emb (Fin m)) (Y : Fin m → A)

/-- It is natural in the labels in the left half. -/
theorem pairAt_natural (g : Emb (Fin r)) {X X' : Fin r → A} (l : X ⟶ X') :
    ((σ.value _).obj ⟨trailMap (rightHalf m f) r g⟩).map (appendMap l (𝟙 Y)) ≫
        (pairAt σ ψ f Y g X').hom =
      (pairAt σ ψ f Y g X).hom ≫ ((σ.value r).obj ⟨g⟩).map l ▷ σ.value.obj f Y :=
  (((pairHom σ ψ f Y).iso r).hom.app ⟨g⟩).naturality l

/-- It follows isotopies in the left half. -/
theorem pairAt_transport {g g' : Emb (Fin r)} (p : Path g g') (X : Fin r → A) :
    σ.value.transport (p.map (trailMap (rightHalf m f) r).continuous) (append X Y) ≪≫
        pairAt σ ψ f Y g' X =
      pairAt σ ψ f Y g X ≪≫ whiskerRightIso (σ.value.transport p X) (σ.value.obj f Y) :=
  Iso.ext (congr_app (((pairHom σ ψ f Y).iso r).hom.naturality
    (X := ⟨g⟩) (Y := ⟨g'⟩) (Path.Homotopic.Quotient.mk p)) X)

/-- It follows renumberings in the left half. -/
theorem pairAt_move (τ : Equiv.Perm (Fin r)) (g : DiscEmbeddings orientation r) (X : Fin r → A) :
    trailRelabelAt σ (rightHalf m f) Y τ g X ≪≫ pairAt σ ψ f Y g X =
      pairAt σ ψ f Y ((DiscConfiguration.relabel τ).precomp g) (X ∘ τ) ≪≫
        whiskerRightIso (σ.move τ rfl rfl) (σ.value.obj f Y) :=
  Iso.ext ((congr_app (congr_app ((pairHom σ ψ f Y).relabel_comm τ) ⟨g⟩) X).trans
    (congrArg (_ ≫ ·) (congrArg (· ▷ σ.value.obj f Y) (Category.id_comp _).symm)))

/-- It follows splittings in the left half. -/
theorem pairAt_fuse (g : DiscEmbeddings orientation (r + 1)) (X : Fin (r + 2) → A) :
    trailFuseAt σ (rightHalf m f) Y g X ≪≫ pairAt σ ψ f Y g ((DiscTuple.merge A r).obj X) =
      pairAt σ ψ f Y ((DiscConfiguration.pair r).precomp g) X ≪≫
        whiskerRightIso (DiscValue.fuseAt σ.fuse g X) (σ.value.obj f Y) :=
  Iso.ext (congr_app (congr_app ((pairHom σ ψ f Y).fuse_comm r) ⟨g⟩) X)

/-- It follows forgettings in the left half. -/
theorem pairAt_unit (g : DiscEmbeddings orientation (r + 1)) (X : Fin r → A) :
    trailUnitAt σ (rightHalf m f) Y g X ≪≫ pairAt σ ψ f Y g ((DiscTuple.addUnit A r).obj X) =
      pairAt σ ψ f Y ((DiscConfiguration.drop r).precomp g) X ≪≫
        whiskerRightIso (DiscValue.unitAt σ.unit g X) (σ.value.obj f Y) :=
  Iso.ext (congr_app (congr_app ((pairHom σ ψ f Y).unit_comm r) ⟨g⟩) X)

variable {f Y} {m' : ℕ} {f' : Emb (Fin m')} {Y' : Fin m' → A}

/-- A change in the right half is known at the whole disc. -/
theorem pairAt_change
    (t : (trail σ (rightHalf m f) Y).Transformation (trail σ (rightHalf m' f') Y'))
    (h : σ.value.obj f Y ⟶ σ.value.obj f' Y')
    (a : ∀ X : Fin 1 → A, σ.value.obj (rightHalf m f) (append X Y) ⟶
      σ.value.obj (rightHalf m' f') (append X Y'))
    (ha : ∀ X : Fin 1 → A, ((t.app 1).app ⟨whole⟩).app X ≫
        (σ.value.cast (appendEmb_whole (rightHalf m' f')) rfl).hom =
      (σ.value.cast (appendEmb_whole (rightHalf m f)) rfl).hom ≫ a X)
    (hw : ∀ X : Fin 1 → A, a X ≫ (besideIso σ ψ X f' Y').hom =
      (besideIso σ ψ X f Y).hom ≫ X 0 ◁ h)
    (g : Emb (Fin r)) (X : Fin r → A) :
    ((t.app r).app ⟨g⟩).app X ≫ (pairAt σ ψ f' Y' g X).hom =
      (pairAt σ ψ f Y g X).hom ≫ σ.value.obj g X ◁ h := by
  have hwhole : t.atOneDisc whole ≫ (pairWhole σ ψ f' Y').hom =
      (pairWhole σ ψ f Y).hom ≫
        (postcompMap σ ((curriedTensor A).flip.map h)).atOneDisc whole := by
    refine NatTrans.ext (funext fun y => ?_)
    have key : ∀ {P P' Q Q' c V V' e : A} (T : P ⟶ P') (p : P ≅ Q) (p' : P' ≅ Q') (n : Q ⟶ Q')
        (u : Q ≅ c ⊗ V) (u' : Q' ≅ c ⊗ V') (h : V ⟶ V') (q : c ≅ e),
        T ≫ p'.hom = p.hom ≫ n → n ≫ u'.hom = u.hom ≫ c ◁ h →
        T ≫ (p' ≪≫ u' ≪≫ whiskerRightIso q V').hom =
          (p ≪≫ u ≪≫ whiskerRightIso q V).hom ≫ e ◁ h := by
      intro P P' Q Q' c V V' e T p p' n u u' h q hT hn
      simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
      rw [reassoc_of% hT, reassoc_of% hn, whisker_exchange]
    exact key _ _ _ _ _ _ _ _ (ha (unitTuple y)) (hw (unitTuple y))
  have e : composed t (pairHom σ ψ f' Y').toTransformation =
      composed (pairHom σ ψ f Y).toTransformation
        (postcompMap σ ((curriedTensor A).flip.map h)) :=
    transformation_ext ((congrArg (_ ≫ ·) (homOfWhole_atOneDisc _)).trans
      (hwhole.trans (congrArg (· ≫ _) (homOfWhole_atOneDisc _)).symm))
  exact congr_app (congr_app (congrArg (fun t => DiscCocone.Transformation.app t r) e) ⟨g⟩) X

/-- It is natural in the labels in the right half. -/
theorem pairAt_natural_behind {Z : Fin m → A} (l : Y ⟶ Z) (g : Emb (Fin r)) (X : Fin r → A) :
    ((σ.value _).obj ⟨trailMap (rightHalf m f) r g⟩).map (appendMap (𝟙 X) l) ≫
        (pairAt σ ψ f Z g X).hom =
      (pairAt σ ψ f Y g X).hom ≫ σ.value.obj g X ◁ ((σ.value m).obj ⟨f⟩).map l :=
  pairAt_change σ ψ (trailLabels σ (rightHalf m f) l) (((σ.value m).obj ⟨f⟩).map l) _
    (fun X => cast_map σ (appendEmb_whole (rightHalf m f)) (appendMap (𝟙 X) l))
    (fun X => (besideIso_natural σ ψ (𝟙 X) f l).trans
      (congrArg (_ ≫ ·) (id_tensorHom _ _))) g X

omit [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
/-- Transports along equal paths, with the endpoints identified. -/
theorem transport_cast {n : ℕ} {a b c d : DiscEmbeddings orientation n} (ha : a = c) (hb : b = d)
    (p : Path a b) (q : Path c d) (h : ∀ t, p t = q t) (Z : Fin n → A) :
    (σ.value.transport p Z).hom ≫ (σ.value.cast hb (rfl : Z = Z)).hom =
      (σ.value.cast ha (rfl : Z = Z)).hom ≫ (σ.value.transport q Z).hom := by
  subst ha hb
  obtain rfl : p = q := Path.ext (funext h)
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- It follows isotopies in the right half. -/
theorem pairAt_transport_behind {f₁ : Emb (Fin m)} (q : Path f f₁) (g : Emb (Fin r))
    (X : Fin r → A) :
    σ.value.transport
        (((q.map (rightHalf m).continuous).prod (Path.refl g)).map (appendEmb m r).continuous)
        (append X Y) ≪≫ pairAt σ ψ f₁ Y g X =
      pairAt σ ψ f Y g X ≪≫ whiskerLeftIso (σ.value.obj g X) (σ.value.transport q Y) :=
  Iso.ext (pairAt_change σ ψ (trailPath σ (q.map (rightHalf m).continuous))
    (σ.value.transport q Y).hom
    (fun X => (σ.value.transport (q.map (rightHalf m).continuous) (append X Y)).hom)
    (fun X => transport_cast σ _ _ _ _ (fun _ => appendEmb_whole _) (append X Y))
    (fun X => congrArg Iso.hom (besideIso_transport σ ψ X q Y)) g X)

omit [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
/-- A move between equal families. -/
theorem move_cast {n : ℕ} (π : Equiv.Perm (Fin n)) {a b c d : DiscEmbeddings orientation n}
    (ha : a = c) (hb : b = d) {U U' : Fin n → A}
    (he : a = (DiscConfiguration.relabel π).precomp b) (hU : U' = U ∘ π)
    (he' : c = (DiscConfiguration.relabel π).precomp d) :
    (σ.move π he hU).hom ≫ (σ.value.cast hb (rfl : U = U)).hom =
      (σ.value.cast ha (rfl : U' = U')).hom ≫ (σ.move π he' hU).hom := by
  subst ha hb
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The right half of a renumbered family. -/
theorem rightHalf_relabel (τ : Equiv.Perm (Fin m)) (f : Emb (Fin m)) :
    rightHalf m ((DiscConfiguration.relabel τ).precomp f) =
      (DiscConfiguration.relabel (fixFirst τ)).precomp (rightHalf m f) := by
  rw [relabel_precomp_eq_select (fixFirst τ)]
  show Emb.select (slotFirst m) (slotFirst m).injective (appendEmb 1 m (halvesBack, _)) = _
  refine (congrArg (fun x => Emb.select (slotFirst m) (slotFirst m).injective x)
    ((appendEmb_relabel τ halvesBack f).trans (relabel_precomp_eq_select _ _))).trans ?_
  refine Emb.ext' fun i z => congrArg (fun p => (appendEmb 1 m (halvesBack, f)).1 (p, z)) ?_
  exact Fin.cases (appendPerm_back τ (0 : Fin 1)) (fun j => appendPerm_front τ j) i

/-- It follows renumberings in the right half. -/
theorem pairAt_move_behind (τ : Equiv.Perm (Fin m)) {f₀ : Emb (Fin m)} {Y₀ : Fin m → A}
    (hf : f₀ = (DiscConfiguration.relabel τ).precomp f) (hY : Y₀ = Y ∘ τ) (g : Emb (Fin r))
    (X : Fin r → A)
    (he : appendEmb m r (rightHalf m f₀, g) =
      (DiscConfiguration.relabel (behindPerm τ r)).precomp (appendEmb m r (rightHalf m f, g)))
    (hX : append X Y₀ = append X Y ∘ behindPerm τ r) :
    σ.move (behindPerm τ r) he hX ≪≫ pairAt σ ψ f Y g X =
      pairAt σ ψ f₀ Y₀ g X ≪≫ whiskerLeftIso (σ.value.obj g X) (σ.move τ hf hY) :=
  Iso.ext (pairAt_change σ ψ
    (trailBehind σ τ ((congrArg (rightHalf m) hf).trans (rightHalf_relabel τ f)) hY)
    (σ.move τ hf hY).hom
    (fun X => (σ.move (fixFirst τ) ((congrArg (rightHalf m) hf).trans (rightHalf_relabel τ f))
      ((congrArg (append X) hY).trans (append_behindPerm τ X Y))).hom)
    (fun _ => move_cast σ (fixFirst τ) _ _ _ _ _)
    (fun X => congrArg Iso.hom (besideIso_move σ ψ X τ hf hY _ _)) g X)

omit [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
/-- An operation between equal families. -/
theorem finOp_cast {n n₀ n' m₀ : ℕ} (O : NaturalOp σ n n₀) {q' : Fin n ≃ Fin n'}
    {q : Fin n₀ ≃ Fin m₀} {a c : DiscEmbeddings orientation n'}
    {b d : DiscEmbeddings orientation m₀} (ha : a = c) (hb : b = d)
    {U' : Fin n' → A} {U : Fin m₀ → A}
    (h : numbered q' a = O.config.precomp (numbered q b)) (hU : O.label.obj (U' ∘ q') = U ∘ q)
    (h' : numbered q' c = O.config.precomp (numbered q d)) :
    (finOp σ O q' q h hU).hom ≫ (σ.value.cast hb (rfl : U = U)).hom =
      (σ.value.cast ha (rfl : U' = U')).hom ≫ (finOp σ O q' q h' hU).hom := by
  subst ha hb
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The left half of two. -/
theorem rightHalf_zero {n : ℕ} (f : Emb (Fin n)) (z : PlaneDisc) :
    (rightHalf n f).1 (0, z) = halvesBack.1 (Fin.succ 0, z) :=
  appendEmb_back halvesBack f 0 z

/-- The right half of a family is the family in the right half. -/
theorem rightHalf_succ {n : ℕ} (f : Emb (Fin n)) (j : Fin n) (z : PlaneDisc) :
    (rightHalf n f).1 (j.succ, z) = halvesBack.1 (0, toDisc (f.1 (j, z))) :=
  appendEmb_front halvesBack f j z

/-- The right half of a split family. -/
theorem select_rightHalf_pair {s : ℕ} (f : DiscEmbeddings orientation (s + 1)) :
    Emb.select Fin.succ (Fin.succ_injective _)
        (rightHalf (s + 2) ((DiscConfiguration.pair s).precomp f)) =
      (DiscConfiguration.pair s).precomp
        (Emb.select Fin.succ (Fin.succ_injective _) (rightHalf (s + 1) f)) := by
  refine Emb.ext' fun j z => ?_
  refine (rightHalf_succ _ j z).trans ?_
  exact (rightHalf_succ f _ _).symm

/-- The right half of a forgotten family. -/
theorem select_rightHalf_drop {s : ℕ} (f : DiscEmbeddings orientation (s + 1)) :
    Emb.select Fin.succ (Fin.succ_injective _)
        (rightHalf s ((DiscConfiguration.drop s).precomp f)) =
      (DiscConfiguration.drop s).precomp
        (Emb.select Fin.succ (Fin.succ_injective _) (rightHalf (s + 1) f)) := by
  refine Emb.ext' fun j z => ?_
  refine (rightHalf_succ _ j z).trans ?_
  exact (rightHalf_succ f _ _).symm

/-- It follows splittings in the right half. -/
theorem pairAt_fuse_behind {s : ℕ} (f : DiscEmbeddings orientation (s + 1)) (Y : Fin (s + 2) → A)
    (g : Emb (Fin r)) (X : Fin r → A)
    (h : numbered (backTwo s r)
        (trailMap (rightHalf (s + 2) ((DiscConfiguration.pair s).precomp f)) r g) =
      (DiscConfiguration.pair (s + r)).precomp
        (numbered (backFirst s r) (trailMap (rightHalf (s + 1) f) r g)))
    (hX : (DiscTuple.merge A (s + r)).obj (append X Y ∘ backTwo s r) =
      append X ((DiscTuple.merge A s).obj Y) ∘ backFirst s r) :
    finOp σ (fuseOp σ (s + r)) (backTwo s r) (backFirst s r) h hX ≪≫
        pairAt σ ψ f ((DiscTuple.merge A s).obj Y) g X =
      pairAt σ ψ ((DiscConfiguration.pair s).precomp f) Y g X ≪≫
        whiskerLeftIso (σ.value.obj g X) (DiscValue.fuseAt σ.fuse f Y) := by
  have h₀ : ∀ z, (rightHalf (s + 2) ((DiscConfiguration.pair s).precomp f)).1 (0, z) =
      (rightHalf (s + 1) f).1 (0, z) :=
    fun z => (rightHalf_zero _ z).trans (rightHalf_zero _ z).symm
  exact Iso.ext (pairAt_change σ ψ (trailFuseBehind σ h₀ (select_rightHalf_pair f) rfl)
    (DiscValue.fuseAt σ.fuse f Y).hom
    (fun X => (finOp σ (fuseOp σ (s + 1)) (backTwo s 1) (backFirst s 1)
      ((congrArg (numbered (backTwo s 1)) (appendEmb_whole _).symm).trans
        ((numbered_backTwo h₀ (select_rightHalf_pair f) whole).trans
          (congrArg (fun z => (DiscConfiguration.pair (s + 1)).precomp (numbered (backFirst s 1) z))
            (appendEmb_whole _)))) (merge_append_backTwo X rfl)).hom)
    (fun X => finOp_cast σ _ _ _ _ _ _)
    (fun X => congrArg Iso.hom (besideIso_fuse σ ψ X f Y _ _)) g X)

/-- It follows forgettings in the right half. -/
theorem pairAt_unit_behind {s : ℕ} (f : DiscEmbeddings orientation (s + 1)) (Y : Fin s → A)
    (g : Emb (Fin r)) (X : Fin r → A)
    (h : numbered (Equiv.refl _)
        (trailMap (rightHalf s ((DiscConfiguration.drop s).precomp f)) r g) =
      (DiscConfiguration.drop (s + r)).precomp
        (numbered (backFirst s r) (trailMap (rightHalf (s + 1) f) r g)))
    (hX : (DiscTuple.addUnit A (s + r)).obj (append X Y ∘ Equiv.refl _) =
      append X ((DiscTuple.addUnit A s).obj Y) ∘ backFirst s r) :
    finOp σ (unitOp σ (s + r)) (Equiv.refl _) (backFirst s r) h hX ≪≫
        pairAt σ ψ f ((DiscTuple.addUnit A s).obj Y) g X =
      pairAt σ ψ ((DiscConfiguration.drop s).precomp f) Y g X ≪≫
        whiskerLeftIso (σ.value.obj g X) (DiscValue.unitAt σ.unit f Y) := by
  have h₀ : ∀ z, (rightHalf s ((DiscConfiguration.drop s).precomp f)).1 (0, z) =
      (rightHalf (s + 1) f).1 (0, z) :=
    fun z => (rightHalf_zero _ z).trans (rightHalf_zero _ z).symm
  exact Iso.ext (pairAt_change σ ψ (trailUnitBehind σ h₀ (select_rightHalf_drop f) rfl)
    (DiscValue.unitAt σ.unit f Y).hom
    (fun X => (finOp σ (unitOp σ (s + 1)) (Equiv.refl _) (backFirst s 1)
      ((congrArg (numbered (Equiv.refl _)) (appendEmb_whole _).symm).trans
        ((numbered_backFirst h₀ (select_rightHalf_drop f) whole).trans
          (congrArg (fun z => (DiscConfiguration.drop (s + 1)).precomp (numbered (backFirst s 1) z))
            (appendEmb_whole _)))) (addUnit_append_backFirst X rfl)).hom)
    (fun X => finOp_cast σ _ _ _ _ _ _)
    (fun X => congrArg Iso.hom (besideIso_unit σ ψ X f Y _ _)) g X)

end FactorizationHomology.Bridge.HalfPlane

end
