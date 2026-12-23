/-
Labels, isotopies and renumberings of the bystanders as transformations of trailing cocones.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Trail
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Transformations

/-!
# Changes of bystanders

Maps of the labels of the bystanders, isotopies of the family of discs and renumberings of the
bystanders commute with the operations in front.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.trailLabels`, `trailPath`, `trailBehind`: the
  transformations.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u vE uE

variable {m : ℕ} {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  (σ : DiscCocone k A E orientation)

variable {m' : ℕ} {e : Emb (Fin (m + 1))} {Y : Fin m → A} {e' : Emb (Fin (m' + 1))}
  {Y' : Fin m' → A}

/-- A transformation of trailing cocones from its components. -/
def trailTransformation
    (a : ∀ (r : ℕ) (g : DiscEmbeddings orientation r) (X : Fin r → A),
      σ.value.obj (trailMap e r g) (append X Y) ⟶ σ.value.obj (trailMap e' r g) (append X Y'))
    (hlabel : ∀ (r : ℕ) (g : DiscEmbeddings orientation r) {X X' : Fin r → A} (f : X ⟶ X'),
      ((σ.value _).obj ⟨trailMap e r g⟩).map (appendMap f (𝟙 Y)) ≫ a r g X' =
        a r g X ≫ ((σ.value _).obj ⟨trailMap e' r g⟩).map (appendMap f (𝟙 Y')))
    (hpath : ∀ (r : ℕ) {g g' : DiscEmbeddings orientation r} (p : Path g g') (X : Fin r → A),
      (σ.value.transport (p.map (trailMap e r).continuous) (append X Y)).hom ≫ a r g' X =
        a r g X ≫ (σ.value.transport (p.map (trailMap e' r).continuous) (append X Y')).hom)
    (hrelabel : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (g : DiscEmbeddings orientation r)
      (X : Fin r → A), (trailRelabelAt σ e Y τ g X).hom ≫ a r g X =
        a r ((DiscConfiguration.relabel τ).precomp g) (X ∘ τ) ≫
          (trailRelabelAt σ e' Y' τ g X).hom)
    (hfuse : ∀ {r : ℕ} (g : DiscEmbeddings orientation (r + 1)) (X : Fin (r + 2) → A),
      (trailFuseAt σ e Y g X).hom ≫ a (r + 1) g ((DiscTuple.merge A r).obj X) =
        a (r + 2) ((DiscConfiguration.pair r).precomp g) X ≫ (trailFuseAt σ e' Y' g X).hom)
    (hunit : ∀ {r : ℕ} (g : DiscEmbeddings orientation (r + 1)) (X : Fin r → A),
      (trailUnitAt σ e Y g X).hom ≫ a (r + 1) g (Fin.cons (𝟙_ A) X) =
        a r ((DiscConfiguration.drop r).precomp g) X ≫ (trailUnitAt σ e' Y' g X).hom) :
    (trail σ e Y).Transformation (trail σ e' Y') where
  app r :=
    { app := fun g => { app := a r g.as, naturality := fun _ _ f => hlabel r g.as f }
      naturality := fun g g' p => by
        induction p using Quotient.inductionOn with
        | _ p => exact NatTrans.ext (funext fun X => hpath r p X) }
  relabel_comm τ := by
    ext g X
    exact hrelabel τ g.as X
  fuse_comm r := by
    ext g X
    exact hfuse g.as X
  unit_comm r := by
    ext g X
    exact hunit g.as X

variable (e)

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- Maps in front and behind commute. -/
theorem appendMap_swap {r : ℕ} {X X' : Fin r → A} (f : X ⟶ X') {Z : Fin m → A} (g : Y ⟶ Z) :
    appendMap f (𝟙 Y) ≫ appendMap (𝟙 X') g = appendMap (𝟙 X) g ≫ appendMap f (𝟙 Z) := by
  rw [← appendMap_comp, ← appendMap_comp, Category.comp_id, Category.comp_id, Category.id_comp,
    Category.id_comp]

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- Merging in front of changed labels. -/
theorem merge_appendMap_behind {r : ℕ} (X : Fin (r + 2) → A) {Z : Fin m → A} (g : Y ⟶ Z) :
    (DiscTuple.merge A (m + r)).map (appendMap (n := r + 2) (𝟙 X) g) =
      appendMap (n := r + 1) (𝟙 ((DiscTuple.merge A r).obj X)) g :=
  funext (Fin.cases (id_tensorHom_id _ _) fun _ => rfl)

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- Forgetting in front of changed labels. -/
theorem addUnit_appendMap_behind {r : ℕ} (X : Fin r → A) {Z : Fin m → A} (g : Y ⟶ Z) :
    (DiscTuple.addUnit A (m + r)).map (appendMap (n := r) (𝟙 X) g) =
      appendMap (n := r + 1) (𝟙 (Fin.cons (𝟙_ A) X : Fin (r + 1) → A)) g :=
  funext (Fin.cases rfl fun _ => rfl)

/-- A map of the labels of the bystanders. -/
def trailLabels {Z : Fin m → A} (g : Y ⟶ Z) :
    (trail σ e Y).Transformation (trail σ e Z) :=
  trailTransformation σ
    (fun r x X => ((σ.value _).obj ⟨trailMap e r x⟩).map (appendMap (𝟙 X) g))
    (fun r x X X' f => by rw [← Functor.map_comp, ← Functor.map_comp, appendMap_swap f g])
    (fun r x x' p X => ((σ.value _).map _).naturality (appendMap (𝟙 X) g) |>.symm)
    (fun {r} τ x X => (σ.move_natural (appendPerm τ) _ _ _ (appendMap (𝟙 X) g)
      (appendMap (𝟙 (X ∘ τ)) g) (forall_append (fun i => by
        have h₁ := (comp_eqToHom_iff _ _ _).1 (appendMap_front (𝟙 (X ∘ τ)) g i)
        have h₂ := (comp_eqToHom_iff _ _ _).1 (appendMap_front (𝟙 X) g (τ i))
        have key : ∀ {p p' : Fin (m + r)} (h : p = p'), appendMap (𝟙 X) g p =
            eqToHom (by rw [h]) ≫ appendMap (𝟙 X) g p' ≫ eqToHom (by rw [h]) := fun h => by
          subst h
          simp
        rw [key (appendPerm_front τ i), h₂, h₁]
        simp)
        fun j => by
        have h₁ := (comp_eqToHom_iff _ _ _).1 (appendMap_back (𝟙 (X ∘ τ)) g j)
        have h₂ := (comp_eqToHom_iff _ _ _).1 (appendMap_back (𝟙 X) g j)
        have key : ∀ {p p' : Fin (m + r)} (h : p = p'), appendMap (𝟙 X) g p =
            eqToHom (by rw [h]) ≫ appendMap (𝟙 X) g p' ≫ eqToHom (by rw [h]) := fun h => by
          subst h
          simp
        rw [key (appendPerm_back τ j), h₂, h₁]
        simp)).symm)
    (fun {r} x X => by
      have h := (fuseOp σ (m + r)).natural (appendEmb_pair e x)
        (X := append (n := r + 2) X Y) (Y := append (n := r + 2) X Z)
        (X' := append (n := r + 1) ((DiscTuple.merge A r).obj X) Y)
        (Y' := append (n := r + 1) ((DiscTuple.merge A r).obj X) Z) rfl rfl
        (appendMap (𝟙 X) g) (appendMap (𝟙 ((DiscTuple.merge A r).obj X)) g)
        ((Category.comp_id _).trans ((merge_appendMap_behind X g).trans (Category.id_comp _).symm))
      have key : ∀ {a b b' d c d' : E} (p : a ⟶ b) (q : b ⟶ b') (r : b' ⟶ d) (q' : a ⟶ c)
          (r' : c ⟶ d') (s : d' ⟶ d), p ≫ q ≫ r ≫ 𝟙 d = (q' ≫ r' ≫ 𝟙 d') ≫ s →
          (q' ≫ r') ≫ s = p ≫ q ≫ r := fun p q r q' r' s h => by simpa using h.symm
      exact key _ _ _ _ _ _ h)
    (fun {r} x X => by
      have h := (unitOp σ (m + r)).natural (appendEmb_drop e x)
        (X := append X Y) (Y := append X Z)
        (X' := append (n := r + 1) ((DiscTuple.addUnit A r).obj X) Y)
        (Y' := append (n := r + 1) ((DiscTuple.addUnit A r).obj X) Z) rfl rfl
        (appendMap (𝟙 X) g) (appendMap (𝟙 ((DiscTuple.addUnit A r).obj X)) g)
        ((Category.comp_id _).trans ((addUnit_appendMap_behind X g).trans
          (Category.id_comp _).symm))
      have key : ∀ {a b b' d c d' : E} (p : a ⟶ b) (q : b ⟶ b') (r : b' ⟶ d) (q' : a ⟶ c)
          (r' : c ⟶ d') (s : d' ⟶ d), p ≫ q ≫ r ≫ 𝟙 d = (q' ≫ r' ≫ 𝟙 d') ≫ s →
          (q' ≫ r') ≫ s = p ≫ q ≫ r := fun p q r q' r' s h => by simpa using h.symm
      exact key _ _ _ _ _ _ h)

variable {e}

/-- An isotopy of the family of discs. -/
def trailPath {f : Emb (Fin (m + 1))} (q : Path e f) :
    (trail σ e Y).Transformation (trail σ f Y) :=
  trailTransformation σ
    (fun r g X => (σ.value.transport
      ((q.prod (Path.refl g)).map (appendEmb m r).continuous) (append X Y)).hom)
    (fun r g X X' h => ((σ.value _).map (X := FundamentalGroupoid.mk (trailMap e r g))
      (Y := FundamentalGroupoid.mk (trailMap f r g))
      (Path.Homotopic.Quotient.mk 
        ((q.prod (Path.refl g)).map (appendEmb m r).continuous))).naturality
        (appendMap h (𝟙 Y)))
    (fun r g g' p X => by
      have key : ((Path.refl e).prod p).trans (q.prod (Path.refl g')) |>.Homotopic
          ((q.prod (Path.refl g)).trans ((Path.refl f).prod p)) := by
        rw [Path.trans_prod_eq_prod_trans, Path.trans_prod_eq_prod_trans]
        exact ⟨Path.Homotopic.prodHomotopy
          ((Path.Homotopy.reflTrans q).trans (Path.Homotopy.transRefl q).symm)
          ((Path.Homotopy.transRefl p).trans (Path.Homotopy.reflTrans p).symm)⟩
      have hmap : (p.map (trailMap e r).continuous) =
          ((Path.refl e).prod p).map (appendEmb m r).continuous := Path.ext rfl
      have hmap' : (p.map (trailMap f r).continuous) =
          ((Path.refl f).prod p).map (appendEmb m r).continuous := Path.ext rfl
      rw [hmap, hmap']
      have h := (Quotient.sound (key.map ⟨_, (appendEmb m r).continuous⟩) :
        Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _)
      rw [Path.map_trans, Path.map_trans] at h
      have c : ∀ {a b c : Emb (Fin (m + r))} (u : Path a b) (v : Path b c),
          (σ.value _).map (X := FundamentalGroupoid.mk a) (Y := FundamentalGroupoid.mk c)
            (Path.Homotopic.Quotient.mk (u.trans v)) =
          (σ.value _).map (X := FundamentalGroupoid.mk a) (Y := FundamentalGroupoid.mk b)
              (Path.Homotopic.Quotient.mk u) ≫
            (σ.value _).map (X := FundamentalGroupoid.mk b) (Y := FundamentalGroupoid.mk c)
              (Path.Homotopic.Quotient.mk v) :=
        fun {a b c} u v => (σ.value (m + r)).map_comp (X := FundamentalGroupoid.mk a)
          (Y := FundamentalGroupoid.mk b) (Z := FundamentalGroupoid.mk c)
          (Path.Homotopic.Quotient.mk u) (Path.Homotopic.Quotient.mk v)
      exact congr_app ((c _ _).symm.trans ((congrArg (fun z => (σ.value _).map
        (X := FundamentalGroupoid.mk (appendEmb m r (e, g)))
        (Y := FundamentalGroupoid.mk (appendEmb m r (f, g'))) z) h).trans (c _ _))) (append X Y))
    (fun {r} τ g X => (congrArg Iso.hom (σ.transport_move (appendPerm τ)
      ((q.prod (Path.refl g)).map (appendEmb m r).continuous)
      ((q.prod (Path.refl ((DiscConfiguration.relabel τ).precomp g))).map
        (appendEmb m r).continuous)
      (fun t => appendEmb_relabel τ (q t) g) (appendEmb_relabel τ e g) (appendEmb_relabel τ f g)
      (append_comp_appendPerm X Y τ))).symm)
    (fun {r} g X => (congrArg Iso.hom
      (((congrArg (_ ≪≫ ·) ((congrArg (_ ≪≫ ·) (Iso.trans_refl _)).symm)).trans
        ((fuseOp σ (m + r)).transport ((q.prod (Path.refl g)).map (appendEmb m (r + 1)).continuous)
          ((q.prod (Path.refl ((DiscConfiguration.pair r).precomp g))).map
            (appendEmb m (r + 2)).continuous)
          (fun t => appendEmb_pair (q t) g) (appendEmb_pair e g) (appendEmb_pair f g)
          (X := append (n := r + 2) X Y)
          (X' := append (n := r + 1) ((DiscTuple.merge A r).obj X) Y) rfl)).trans
        (congrArg (· ≪≫ _) (congrArg (_ ≪≫ ·) (Iso.trans_refl _))))).symm)
    (fun {r} g X => (congrArg Iso.hom
      (((congrArg (_ ≪≫ ·) ((congrArg (_ ≪≫ ·) (Iso.trans_refl _)).symm)).trans
        ((unitOp σ (m + r)).transport ((q.prod (Path.refl g)).map (appendEmb m (r + 1)).continuous)
          ((q.prod (Path.refl ((DiscConfiguration.drop r).precomp g))).map
            (appendEmb m r).continuous)
          (fun t => appendEmb_drop (q t) g) (appendEmb_drop e g) (appendEmb_drop f g)
          (X := append X Y)
          (X' := append (n := r + 1) ((DiscTuple.addUnit A r).obj X) Y) rfl)).trans
        (congrArg (· ≪≫ _) (congrArg (_ ≪≫ ·) (Iso.trans_refl _))))).symm)

/-- A renumbering of the bystanders. -/
def behindPerm (τ : Equiv.Perm (Fin m)) : ∀ n : ℕ, Equiv.Perm (Fin (m + n))
  | 0 => τ
  | n + 1 => fixFirst (behindPerm τ n)

/-- It fixes the front. -/
theorem behindPerm_front (τ : Equiv.Perm (Fin m)) :
    ∀ {n : ℕ} (i : Fin n), behindPerm τ n (front i) = front i
  | 0, i => i.elim0
  | _ + 1, i => Fin.cases rfl (fun j => congrArg Fin.succ (behindPerm_front τ j)) i

/-- It renumbers the bystanders. -/
theorem behindPerm_back (τ : Equiv.Perm (Fin m)) :
    ∀ {n : ℕ} (j : Fin m), behindPerm τ n (back j) = back (τ j)
  | 0, _ => rfl
  | _ + 1, j => congrArg Fin.succ (behindPerm_back τ j)

/-- It commutes with renumberings of the front. -/
theorem behindPerm_appendPerm (τ : Equiv.Perm (Fin m)) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    behindPerm τ n * appendPerm π = appendPerm π * behindPerm τ n :=
  Equiv.ext (forall_append (fun i => by simp [behindPerm_front])
    fun j => by simp [behindPerm_back])

omit [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  [Preadditive A] in
/-- Labels of renumbered bystanders. -/
theorem append_behindPerm (τ : Equiv.Perm (Fin m)) {n : ℕ} (X : Fin n → A) (Z : Fin m → A) :
    append X (Z ∘ τ) = append X Z ∘ behindPerm τ n :=
  funext (forall_append (fun i => by simp [append_front, behindPerm_front])
    fun j => by simp [append_back, behindPerm_back])

/-- Families with renumbered bystanders. -/
theorem appendEmb_behind (τ : Equiv.Perm (Fin m)) {n : ℕ} (f : Emb (Fin (m + 1)))
    (g : Emb (Fin n)) :
    appendEmb m n ((DiscConfiguration.relabel (fixFirst τ)).precomp f, g) =
      (DiscConfiguration.relabel (behindPerm τ n)).precomp (appendEmb m n (f, g)) := by
  refine (appendEmb_ext (fun i z => ?_) fun j z => ?_).symm <;>
    rw [relabel_precomp_eq_select, Emb.select_apply]
  · rw [behindPerm_front, appendEmb_front, relabel_precomp_eq_select, Emb.select_apply]
    rfl
  · rw [behindPerm_back, appendEmb_back, relabel_precomp_eq_select, Emb.select_apply]
    rfl

/-- A renumbering of the bystanders, as a transformation. -/
def trailBehind (τ : Equiv.Perm (Fin m)) {f : Emb (Fin (m + 1))} {Z : Fin m → A}
    (hf : e = (DiscConfiguration.relabel (fixFirst τ)).precomp f) (hY : Y = Z ∘ τ) :
    (trail σ e Y).Transformation (trail σ f Z) :=
  trailTransformation σ
    (fun r g X => (σ.move (behindPerm τ r)
      ((congrArg (fun x => appendEmb m r (x, g)) hf).trans (appendEmb_behind τ f g))
      ((congrArg (append X) hY).trans (append_behindPerm τ X Z))).hom)
    (fun r g X X' h => σ.move_natural (behindPerm τ r) _ _ _ (appendMap h (𝟙 Z))
      (appendMap h (𝟙 Y)) (by
        subst hY
        refine forall_append (fun i => ?_) fun j => ?_
        · have h₁ := (comp_eqToHom_iff _ _ _).1 (appendMap_front h (𝟙 (Z ∘ τ)) i)
          have h₂ := (comp_eqToHom_iff _ _ _).1 (appendMap_front h (𝟙 Z) i)
          have key : ∀ {p p' : Fin (m + r)} (h' : p = p'), appendMap h (𝟙 Z) p =
              eqToHom (by rw [h']) ≫ appendMap h (𝟙 Z) p' ≫ eqToHom (by rw [h']) := fun h' => by
            subst h'
            simp
          rw [key (behindPerm_front τ i), h₂, h₁]
          simp
        · have h₁ := (comp_eqToHom_iff _ _ _).1 (appendMap_back h (𝟙 (Z ∘ τ)) j)
          have h₂ := (comp_eqToHom_iff _ _ _).1 (appendMap_back h (𝟙 Z) (τ j))
          have key : ∀ {p p' : Fin (m + r)} (h' : p = p'), appendMap h (𝟙 Z) p =
              eqToHom (by rw [h']) ≫ appendMap h (𝟙 Z) p' ≫ eqToHom (by rw [h']) := fun h' => by
            subst h'
            simp
          rw [key (behindPerm_back τ j), h₂, h₁]
          simp))
    (fun r g g' p X => congrArg Iso.hom (σ.transport_move (behindPerm τ r)
      (p.map (trailMap f r).continuous) (p.map (trailMap e r).continuous)
      (fun t => (congrArg (fun x => appendEmb m r (x, p t)) hf).trans (appendEmb_behind τ f (p t)))
      _ _ ((congrArg (append X) hY).trans (append_behindPerm τ X Z))))
    (fun {r} π g X => congrArg Iso.hom ((σ.move_trans _ _ _ _ _ _).trans
      ((σ.move_congr (behindPerm_appendPerm τ π) _ _).trans (σ.move_trans _ _ _ _ _ _).symm)))
    (fun {r} g X => ((congrArg Iso.hom (σ.fuse_relabel_cast (r := m + r) (τ := behindPerm τ r)
      (eB := trailMap f _ g) (eB' := trailMap e _ g) (X := append (n := r + 2) X Z)
      (X' := append (n := r + 2) X Y) (rfl : behindPerm τ (r + 2) = _)
      (rfl : behindPerm τ (r + 1) = _) (appendEmb_pair f g) (appendEmb_pair e g) rfl
      ((congrArg (fun x => appendEmb m (r + 2) (x, (DiscConfiguration.pair r).precomp g)) hf).trans
        (appendEmb_behind τ f _))
      ((congrArg (append X) hY).trans (append_behindPerm τ X Z))
      ((congrArg (fun x => appendEmb m (r + 1) (x, g)) hf).trans (appendEmb_behind τ f g))
      ((congrArg (append ((DiscTuple.merge A r).obj X)) hY).trans
        (append_behindPerm τ ((DiscTuple.merge A r).obj X) Z)))).trans
      (congrArg Iso.hom (Iso.refl_trans _))).symm)
    (fun {r} g X => ((congrArg Iso.hom (σ.unit_relabel_cast (r := m + r) (τ := behindPerm τ r)
      (eB := trailMap f _ g) (eB' := trailMap e _ g) (X := append X Z)
      (X' := append X Y) (rfl : behindPerm τ r = _)
      (rfl : behindPerm τ (r + 1) = _) (appendEmb_drop f g) (appendEmb_drop e g) rfl
      ((congrArg (fun x => appendEmb m r (x, (DiscConfiguration.drop r).precomp g)) hf).trans
        (appendEmb_behind τ f _))
      ((congrArg (append X) hY).trans (append_behindPerm τ X Z))
      ((congrArg (fun x => appendEmb m (r + 1) (x, g)) hf).trans (appendEmb_behind τ f g))
      ((congrArg (append (Fin.cons (𝟙_ A) X : Fin (r + 1) → A)) hY).trans
        (append_behindPerm τ (Fin.cons (𝟙_ A) X : Fin (r + 1) → A) Z)))).trans
      (congrArg Iso.hom (Iso.refl_trans _))).symm)

end FactorizationHomology.Bridge.HalfPlane

end
