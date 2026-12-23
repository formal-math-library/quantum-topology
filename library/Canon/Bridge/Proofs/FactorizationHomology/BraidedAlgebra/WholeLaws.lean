/-
The motion of associativity, read at the whole disc.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.ReadingComp

/-!
# Associativity at the whole disc

With the value at the whole disc compared with the identity, the words in renumbering and
splitting at the two ends of the motion of associativity are read as the words in the tensor
product, and the motion as the associator.

## Main results

* `FactorizationHomology.Bridge.HalfPlane.ValComparison.assoc_top`: associativity.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {σ : DiscCocone k A A orientation} {ψ : σ.oneDisc whole ≅ 𝟭 A} {r s : ℕ}

/-- A renumbering as a morphism. -/
abbrev relabelMor (τ : Equiv.Perm (Fin r)) : Mor r r :=
  Mor.inert (fun i => some (τ i)) (Mor.isInert_equiv τ)

variable (σ ψ) in
/-- The reading of a renumbering. -/
abbrev relabelAtMor (τ : Equiv.Perm (Fin r)) :
    (Val σ r r).obj ⟨relabelMor τ⟩ ≅ inertLabel (fun i => some (τ i)) (Mor.isInert_equiv τ) :=
  inertAt σ ψ (fun i => some (τ i)) (Mor.isInert_equiv τ)

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- The labels after a renumbering are the renumbered labels. -/
theorem inertLabel_relabel (τ : Equiv.Perm (Fin r)) (x : Fin r → A) :
    (inertLabel (fun i => some (τ i)) (Mor.isInert_equiv τ)).obj x = x ∘ τ.symm :=
  funext fun j => congrArg x ((Mor.isInert_equiv τ j).choose_spec.2 (τ.symm j)
    (congrArg some (τ.apply_symm_apply j))).symm

/-- Isomorphisms of the label pass through the value at the whole disc. -/
theorem mapIso_top {a b : A} (f : a ≅ b) (T : Fin 0 → A) :
    (σ.value.mapIso whole (DiscTuple.consIso f T)).hom ≫
        (σ.value.cast rfl (eq_update_zero (Fin.cons b T))).hom ≫ ψ.hom.app b =
      (σ.value.cast rfl (eq_update_zero (Fin.cons a T))).hom ≫ ψ.hom.app a ≫ f.hom := by
  have hn := ψ.hom.naturality f.hom
  have hc : ∀ {X Y X' Y' : Fin 1 → A} (hX : X = X') (hY : Y = Y') (g : X ⟶ Y) (g' : X' ⟶ Y'),
      g ≫ eqToHom hY = eqToHom hX ≫ g' →
        ((σ.value 1).obj ⟨whole⟩).map g ≫ (σ.value.cast rfl hY).hom =
          (σ.value.cast rfl hX).hom ≫ ((σ.value 1).obj ⟨whole⟩).map g' := by
    intro X Y X' Y' hX hY g g' h
    subst hX hY
    obtain rfl : g = g' := by simpa using h
    simp [DiscValue.cast]
  have h := hc (eq_update_zero (Fin.cons a T)) (eq_update_zero (Fin.cons b T))
    (DiscTuple.consIso f T).hom ((DiscTuple.update (fun _ : Fin 1 => 𝟙_ A) 0).map f.hom)
    (funext fun i => by
      obtain rfl := Subsingleton.elim i 0
      have hpi : ∀ {X₀ X₁ : Fin 1 → A} (h : X₀ = X₁),
          (eqToHom h : X₀ ⟶ X₁) 0 = eqToHom (congrFun h 0) := fun h => by subst h; rfl
      simp [DiscTuple.update, DiscTuple.consIso]
      erw [hpi, hpi]
      simp
      rfl)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  exact hn

/-- Transport along a motion between equal ends. -/
theorem transportMotion_cast (M : DiscMotion s r) (e : DiscEmbeddings orientation r)
    {x x' y y' : DiscEmbeddings orientation s} (hx : (M.config 0).precomp e = x)
    (hy : (M.config 1).precomp e = y) (hx' : (M.config 0).precomp e = x')
    (hy' : (M.config 1).precomp e = y') (X : Fin s → A) :
    (σ.value.transportMotion M e hx hy X).hom ≫
        (σ.value.cast (hy.symm.trans hy') rfl).hom =
      (σ.value.cast (hx.symm.trans hx') rfl).hom ≫
        (σ.value.transportMotion M e hx' hy' X).hom := by
  subst hx hy hx' hy'
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A path of morphisms through the configurations of a motion acts by it. -/
theorem val_map_motion (M : DiscMotion s 1) {f g : Mor s 1} (P : Path f g)
    (hP : ∀ t, P t = Mor.ofConfig (M.config t)) (hf : IsTotal f) (hg : IsTotal g)
    {d d' : DiscEmbeddings orientation s} (hd : (M.config 0).precomp whole = d)
    (hd' : (M.config 1).precomp whole = d') (hfd : topDiscs hf = d) (hgd : topDiscs hg = d')
    (x : Fin s → A) :
    ((Val σ s 1).map (X := ⟨f⟩) (Y := ⟨g⟩) (Path.Homotopic.Quotient.mk P)).app x 0 ≫
        (topIso σ hg x).hom ≫ (σ.value.cast hgd rfl).hom =
      (topIso σ hf x).hom ≫ (σ.value.cast hfd rfl).hom ≫
        (σ.value.transportMotion M whole hd hd' x).hom := by
  have hd₀ : ∀ {h : Mor s 1} {c : DiscConfiguration s 1}, h = Mor.ofConfig c →
      ∀ i z hi, (c.precomp whole).1 (i, z) = h.disc i 0 hi z := fun e i z hi => by
    subst e
    rfl
  have key := val_map_top σ P hf hg
    (M.path whole (hd.trans hfd.symm) (hd'.trans hgd.symm))
    (fun t i z hi => hd₀ (hP t) i z hi) x
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) key).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  exact transportMotion_cast M whole _ _ hd hd' x

/-- A cast of the discs passes a renumbering. -/
theorem fold_move {e e' d : DiscEmbeddings orientation r} (τ : Equiv.Perm (Fin r)) (he : e = e')
    (hd : d = (DiscConfiguration.relabel τ).precomp e)
    (hd' : d = (DiscConfiguration.relabel τ).precomp e') {X X' : Fin r → A} (hX : X' = X ∘ τ)
    {Z : A} (f : σ.value.obj e' X ⟶ Z) :
    (σ.move τ hd hX).hom ≫ (σ.value.cast he rfl).hom ≫ f =
      (σ.value.cast hd' rfl).hom ≫ (σ.move τ rfl hX).hom ≫ f := by
  subst he hd hX
  simp [DiscValue.cast]

/-- A cast of the discs passes a splitting. -/
theorem fold_fuse {e e' : DiscEmbeddings orientation (r + 1)}
    {d : DiscEmbeddings orientation (r + 2)} (he : e = e')
    (hd : d = (DiscConfiguration.pair r).precomp e)
    (hd' : d = (DiscConfiguration.pair r).precomp e') (X : Fin (r + 2) → A)
    {Z : A} (f : σ.value.obj e' ((DiscTuple.merge A r).obj X) ⟶ Z) :
    (σ.value.cast hd rfl).hom ≫ (DiscValue.fuseAt σ.fuse e X).hom ≫
        (σ.value.cast he rfl).hom ≫ f =
      (σ.value.cast hd' rfl).hom ≫ (DiscValue.fuseAt σ.fuse e' X).hom ≫ f := by
  subst he hd
  simp [DiscValue.cast]

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- An isomorphism and its inverse in the middle of a composite cancel. -/
theorem cancel_mid {Z₀ Z₁ Z₂ Z₃ Z₄ : A} (a : Z₀ ⟶ Z₁) (b : Z₁ ⟶ Z₂) (t : Z₃ ≅ Z₂)
    (r : Z₂ ⟶ Z₄) : (a ≫ b ≫ t.inv) ≫ t.hom ≫ r = a ≫ b ≫ r := by
  simp

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- An isomorphism and its inverse in the middle of a longer composite cancel. -/
theorem cancel_mid' {Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : A} (a : Z₀ ⟶ Z₁) (b : Z₁ ⟶ Z₂) (c : Z₂ ⟶ Z₃)
    (t : Z₄ ≅ Z₃) (r : Z₃ ⟶ Z₅) :
    (a ≫ b ≫ c ≫ t.inv) ≫ t.hom ≫ r = a ≫ b ≫ c ≫ r := by
  simp

/-- The two halves of the whole disc. -/
abbrev wholeHalves : DiscEmbeddings orientation 2 :=
  (DiscConfiguration.pair 0).precomp whole

theorem isTotal_pairMor : IsTotal (pairMor 0) :=
  isTotal_ofConfig _

namespace ValComparison

variable (V : ValComparison σ ψ)

/-- The first two of three multiplied first. -/
abbrev assocLeftMor : Mor 3 1 :=
  (pairMor 1).comp (pairMor 0)

/-- Two exchanged and multiplied. -/
abbrev braidRightMor : Mor 2 1 :=
  (relabelMor (swapFirst 0)).comp (pairMor 0)

/-- The last two of three multiplied first. -/
abbrev assocRightMor : Mor 3 1 :=
  (relabelMor (rotateThree 0)).comp ((pairMor 1).comp braidRightMor)

theorem isTotal_braidRightMor : IsTotal braidRightMor :=
  IsTotal.comp (fun _ => rfl) isTotal_pairMor

theorem isTotal_assocLeftMor : IsTotal assocLeftMor :=
  IsTotal.comp (fun _ => rfl) isTotal_pairMor

theorem isTotal_pairBraidMor : IsTotal ((pairMor 1).comp braidRightMor) :=
  IsTotal.comp (fun _ => rfl) isTotal_braidRightMor

theorem isTotal_assocRightMor : IsTotal assocRightMor :=
  IsTotal.comp (fun _ => rfl) isTotal_pairBraidMor

theorem topDiscs_assocLeftMor :
    topDiscs isTotal_assocLeftMor = (DiscConfiguration.pair 1).precomp wholeHalves :=
  (topDiscs_pair isTotal_pairMor _).trans (congrArg _ (topDiscs_ofConfig _))

theorem topDiscs_braidRightMor :
    topDiscs isTotal_braidRightMor =
      (DiscConfiguration.relabel (swapFirst 0)).precomp wholeHalves :=
  (topDiscs_inert _ _ isTotal_pairMor _).trans (congrArg _ (topDiscs_ofConfig _))

theorem topDiscs_assocRightMor :
    topDiscs isTotal_assocRightMor = (DiscConfiguration.relabel (rotateThree 0)).precomp
      ((DiscConfiguration.pair 1).precomp
        ((DiscConfiguration.relabel (swapFirst 0)).precomp wholeHalves)) :=
  (topDiscs_inert _ _ isTotal_pairBraidMor _).trans (congrArg _
    ((topDiscs_pair isTotal_braidRightMor _).trans (congrArg _ topDiscs_braidRightMor)))

/-- The reading of two exchanged and multiplied. -/
def readBraidRight : (Val σ 2 1).obj ⟨braidRightMor⟩ ≅
    inertLabel _ (Mor.isInert_equiv (swapFirst 0)) ⋙ DiscTuple.merge A 0 :=
  V.readComp (relabelAtMor σ ψ (swapFirst 0)) (mergeAt σ ψ 0)

/-- The reading of the first two multiplied first. -/
def readAssocLeft : (Val σ 3 1).obj ⟨assocLeftMor⟩ ≅
    DiscTuple.merge A 1 ⋙ DiscTuple.merge A 0 :=
  V.readComp (mergeAt σ ψ 1) (mergeAt σ ψ 0)

/-- The reading of the last two multiplied first. -/
def readAssocRight : (Val σ 3 1).obj ⟨assocRightMor⟩ ≅
    inertLabel _ (Mor.isInert_equiv (rotateThree 0)) ⋙ DiscTuple.merge A 1 ⋙
      inertLabel _ (Mor.isInert_equiv (swapFirst 0)) ⋙ DiscTuple.merge A 0 :=
  V.readComp (relabelAtMor σ ψ (rotateThree 0)) (V.readComp (mergeAt σ ψ 1) V.readBraidRight)

/-- The exchange and multiplication at the whole disc. -/
theorem readBraidRight_top (x : Fin 2 → A) :
    (V.readBraidRight.hom.app x 0 : _ ⟶ _) =
      (topIso σ isTotal_braidRightMor x).hom ≫
        (σ.value.cast topDiscs_braidRightMor rfl).hom ≫
        (σ.move (swapFirst 0) rfl (eq_inertLabel_comp (swapFirst 0) _ x)).hom ≫
        (DiscValue.fuseAt σ.fuse whole _).hom ≫
        (σ.value.cast rfl (eq_update_zero _)).hom ≫ ψ.hom.app _ := by
  have h₀ := congrFun (V.readComp_inertAt (fun i => some (swapFirst 0 i))
    (Mor.isInert_equiv (swapFirst 0)) (g := pairMor 0) (mergeAt σ ψ 0) x) 0
  have cross : ∀ (q : (Val σ 2 1).obj ⟨braidRightMor⟩ ≅
      inertLabel _ (Mor.isInert_equiv (swapFirst 0)) ⋙ DiscTuple.merge A 0) 
      (q' : (Val σ (0 + 2) (0 + 1)).obj ⟨(relabelMor (swapFirst 0)).comp (pairMor 0)⟩ ≅
      inertLabel (fun i => some (swapFirst 0 i)) (Mor.isInert_equiv (swapFirst 0)) ⋙
        DiscTuple.merge A 0),
      id q = q' → q.hom.app x 0 = q'.hom.app x 0 := fun q q' h => h ▸ rfl
  refine ((cross V.readBraidRight (V.readComp (relabelAtMor σ ψ (swapFirst 0)) (mergeAt σ ψ 0))
    rfl).trans h₀).trans ?_
  show (((inertIso σ _ _).hom.app ⟨pairMor 0⟩).app x 0) ≫ _ = _
  rw [inertIso_top σ (swapFirst 0) _ isTotal_pairMor isTotal_braidRightMor x, mergeAt_top]
  refine (cancel_mid _ _ (topIso σ isTotal_pairMor _) _).trans (congrArg (_ ≫ ·) ?_)
  exact fold_move _ _ _ _ _ _

/-- The first two multiplied first, at the whole disc. -/
theorem readAssocLeft_top (x : Fin 3 → A) :
    (V.readAssocLeft.hom.app x 0 : _ ⟶ _) =
      (topIso σ isTotal_assocLeftMor x).hom ≫ (σ.value.cast topDiscs_assocLeftMor rfl).hom ≫
        (DiscValue.fuseAt σ.fuse wholeHalves x).hom ≫
        (DiscValue.fuseAt σ.fuse whole ((DiscTuple.merge A 1).obj x)).hom ≫
        (σ.value.cast rfl (eq_update_zero _)).hom ≫ ψ.hom.app _ := by
  have cross : ∀ (q : (Val σ 3 1).obj ⟨assocLeftMor⟩ ≅ DiscTuple.merge A 1 ⋙ DiscTuple.merge A 0)
      (q' : (Val σ (1 + 2) (0 + 1)).obj ⟨(pairMor 1).comp (pairMor 0)⟩ ≅
        DiscTuple.merge A 1 ⋙ DiscTuple.merge A 0),
      id q = q' → q.hom.app x 0 = q'.hom.app x 0 := fun q q' h => h ▸ rfl
  refine ((cross V.readAssocLeft (V.readComp (mergeAt σ ψ 1) (mergeAt σ ψ 0)) rfl).trans
    (congrFun (V.readComp_mergeAt (mergeAt σ ψ 0) x) 0)).trans ?_
  show (((pairIso σ 1).hom.app ⟨pairMor 0⟩).app x 0) ≫ _ = _
  rw [pairIso_top σ isTotal_pairMor isTotal_assocLeftMor x, mergeAt_top]
  refine (cancel_mid' _ _ _ (topIso σ isTotal_pairMor _) _).trans (congrArg (_ ≫ ·) ?_)
  exact fold_fuse _ _ _ _ _

/-- Multiplying after an exchange and a multiplication, at the whole disc. -/
theorem readPairBraid_top (x : Fin 3 → A) :
    ((V.readComp (mergeAt σ ψ 1) V.readBraidRight).hom.app x 0 : _ ⟶ _) =
      (topIso σ isTotal_pairBraidMor x).hom ≫
        (σ.value.cast ((topDiscs_pair isTotal_braidRightMor _).trans
          (congrArg _ topDiscs_braidRightMor)) rfl).hom ≫
        (DiscValue.fuseAt σ.fuse ((DiscConfiguration.relabel (swapFirst 0)).precomp wholeHalves)
          x).hom ≫
        (σ.move (swapFirst 0) rfl (eq_inertLabel_comp (swapFirst 0) _ _)).hom ≫
        (DiscValue.fuseAt σ.fuse whole _).hom ≫
        (σ.value.cast rfl (eq_update_zero _)).hom ≫ ψ.hom.app _ := by
  refine (congrFun (V.readComp_mergeAt V.readBraidRight x) 0).trans ?_
  show (((pairIso σ 1).hom.app ⟨braidRightMor⟩).app x 0) ≫ V.readBraidRight.hom.app _ 0 = _
  rw [pairIso_top σ isTotal_braidRightMor isTotal_pairBraidMor, V.readBraidRight_top]
  refine (cancel_mid' _ _ _ (topIso σ isTotal_braidRightMor _) _).trans (congrArg (_ ≫ ·) ?_)
  exact fold_fuse _ _ _ _ _

/-- The last two multiplied first, at the whole disc. -/
theorem readAssocRight_top (x : Fin 3 → A) :
    (V.readAssocRight.hom.app x 0 : _ ⟶ _) =
      (topIso σ isTotal_assocRightMor x).hom ≫ (σ.value.cast topDiscs_assocRightMor rfl).hom ≫
        (σ.move (rotateThree 0) rfl (eq_inertLabel_comp (rotateThree 0) _ x)).hom ≫
        (DiscValue.fuseAt σ.fuse ((DiscConfiguration.relabel (swapFirst 0)).precomp wholeHalves)
          _).hom ≫
        (σ.move (swapFirst 0) rfl (eq_inertLabel_comp (swapFirst 0) _ _)).hom ≫
        (DiscValue.fuseAt σ.fuse whole _).hom ≫
        (σ.value.cast rfl (eq_update_zero _)).hom ≫ ψ.hom.app _ := by
  let y := (inertLabel (fun i => some (rotateThree 0 i)) (Mor.isInert_equiv (rotateThree 0))).obj x
  have step : ∀ (b : (Val σ (0 + 3) 1).obj ⟨(pairMor 1).comp braidRightMor⟩ ≅
        DiscTuple.merge A 1 ⋙ inertLabel _ (Mor.isInert_equiv (swapFirst 0)) ⋙ DiscTuple.merge A 0)
      (b' : _)
      (q : (Val σ 3 1).obj ⟨assocRightMor⟩ ≅
        inertLabel _ (Mor.isInert_equiv (rotateThree 0)) ⋙ DiscTuple.merge A 1 ⋙
          inertLabel _ (Mor.isInert_equiv (swapFirst 0)) ⋙ DiscTuple.merge A 0),
      b' = V.readComp (mergeAt σ ψ 1) V.readBraidRight →
      id b = b' → q = V.readComp (relabelAtMor σ ψ (rotateThree 0)) b →
      q.hom.app x 0 = ((inertIso σ (fun i => some (rotateThree 0 i))
        (Mor.isInert_equiv (rotateThree 0))).hom.app ⟨(pairMor 1).comp braidRightMor⟩).app x 0 ≫
          b'.hom.app y 0 := by
    intro b b' q _ hb hq
    subst hb hq
    exact congrFun (V.readComp_inertAt (fun i => some (rotateThree 0 i))
      (Mor.isInert_equiv (rotateThree 0)) b x) 0
  refine (step (V.readComp (mergeAt σ ψ 1) V.readBraidRight)
    (V.readComp (mergeAt σ ψ 1) V.readBraidRight) V.readAssocRight rfl rfl rfl).trans ?_
  refine (congrArg₂ (· ≫ ·)
    (inertIso_top σ (rotateThree 0) _ isTotal_pairBraidMor isTotal_assocRightMor x)
    (V.readPairBraid_top y)).trans ?_
  refine (cancel_mid _ _ (topIso σ isTotal_pairBraidMor _) _).trans (congrArg (_ ≫ ·) ?_)
  exact fold_move _ _ _ _ _ _

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- The target of the reading of the last two multiplied first. -/
theorem assocRight_label (x : Fin 3 → A) :
    x 0 ⊗ (x 1 ⊗ x 2) = (inertLabel _ (Mor.isInert_equiv (rotateThree 0)) ⋙ DiscTuple.merge A 1 ⋙
      inertLabel _ (Mor.isInert_equiv (swapFirst 0)) ⋙ DiscTuple.merge A 0).obj x 0 := by
  show _ = (DiscTuple.merge A 0).obj ((inertLabel _ _).obj
    ((DiscTuple.merge A 1).obj ((inertLabel _ _).obj x))) 0
  rw [inertLabel_relabel, inertLabel_relabel]
  rfl

/-- The law of associativity at the whole disc. -/
theorem assoc_whole (a b c : A) (T : Fin 0 → A) {y : Fin 3 → A}
    (hy : (Fin.cons a (Fin.cons b (Fin.cons c T)) : Fin 3 → A) = y ∘ rotateThree 0)
    {z : Fin 2 → A} (hz : (DiscTuple.merge A 1).obj y = z ∘ swapFirst 0)
    (hz₀ : a ⊗ (b ⊗ c) = (DiscTuple.merge A 0).obj z 0) :
    (σ.value.transportMotion (DiscMotion.assoc 0) whole (DiscMotion.assoc_zero whole)
        (DiscMotion.assoc_one whole) (Fin.cons a (Fin.cons b (Fin.cons c T)))).hom ≫
      (σ.move (rotateThree 0) rfl hy).hom ≫
      (DiscValue.fuseAt σ.fuse ((DiscConfiguration.relabel (swapFirst 0)).precomp wholeHalves)
        y).hom ≫
      (σ.move (swapFirst 0) rfl hz).hom ≫
      (DiscValue.fuseAt σ.fuse whole z).hom ≫
      (σ.value.cast rfl (eq_update_zero _)).hom ≫ ψ.hom.app _ =
    ((DiscValue.fuseAt σ.fuse wholeHalves (Fin.cons a (Fin.cons b (Fin.cons c T)))).hom ≫
      (DiscValue.fuseAt σ.fuse whole (Fin.cons (a ⊗ b) (Fin.cons c T))).hom ≫
      (σ.value.cast rfl (eq_update_zero (Fin.cons ((a ⊗ b) ⊗ c) T))).hom ≫
      ψ.hom.app ((a ⊗ b) ⊗ c)) ≫ (α_ a b c).hom ≫ eqToHom hz₀ := by
  obtain rfl : y = Fin.cons b (Fin.cons c (Fin.cons a T)) := funext fun i => by
    rw [show y i = (y ∘ rotateThree 0) ((rotateThree 0).symm i) by simp, ← hy]
    revert i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  obtain rfl : z = Fin.cons a (Fin.cons (b ⊗ c) T) := funext fun i => by
    rw [show z i = (z ∘ swapFirst 0) ((swapFirst 0).symm i) by simp, ← hz]
    revert i
    exact Fin.cases rfl (Fin.cases rfl fun i => i.elim0)
  have law := congrArg Iso.hom (σ.fuse_assoc whole a b c T)
  have hm := mapIso_top (σ := σ) (ψ := ψ) (α_ a b c) T
  have key : ∀ {Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ Z₇ W₁ W₂ U U' V' : A} (t : Z₀ ⟶ Z₁) (m₁ : Z₁ ⟶ Z₂)
      (f₁ : Z₂ ⟶ Z₃) (m₂ : Z₃ ⟶ Z₄) (f₂ : Z₄ ⟶ Z₅) (cz : Z₅ ⟶ Z₆) (p : Z₆ ⟶ Z₇) (g₁ : Z₀ ⟶ W₁)
      (g₂ : W₁ ⟶ W₂) (μ : W₂ ⟶ Z₅) (cl : W₂ ⟶ U) (q : U ⟶ U') (al : U' ⟶ V') (e : V' ⟶ Z₇)
      (cz' : Z₅ ⟶ Z₆), g₁ ≫ g₂ ≫ μ = t ≫ m₁ ≫ f₁ ≫ m₂ ≫ f₂ → μ ≫ cz' ≫ p = cl ≫ q ≫ al ≫ e →
      cz = cz' →
        t ≫ m₁ ≫ f₁ ≫ m₂ ≫ f₂ ≫ cz ≫ p = (g₁ ≫ g₂ ≫ cl ≫ q) ≫ al ≫ e := by
    intro Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ Z₇ W₁ W₂ U U' V' t m₁ f₁ m₂ f₂ cz p g₁ g₂ μ cl q al e cz' h₁ h₂ h₃
    subst h₃
    simp only [Category.assoc]
    rw [← reassoc_of% h₁, h₂]
  refine key _ _ _ _ _ _ _ _ _
    (σ.value.mapIso whole (DiscTuple.consIso (α_ a b c) T)).hom _ _ _ _ _ ?_ ?_ rfl
  · refine law.trans ?_
    simp only [DiscValue.transportMotion, DiscCocone.move, Iso.trans_hom, Category.assoc]
    exact congrArg (fun t => _ ≫ _ ≫ _ ≫ _ ≫ t) (Category.assoc _ _ _).symm
  · refine hm.trans ?_
    show _ = _ ≫ _ ≫ _ ≫ 𝟙 _
    rw [Category.comp_id]

/-- The motion of associativity is the associator. -/
theorem assoc_top (P : Path assocLeftMor assocRightMor)
    (hP : ∀ t, P t = Mor.ofConfig ((DiscMotion.assoc 0).config t)) (x : Fin 3 → A) :
    ((Val σ 3 1).map (X := ⟨assocLeftMor⟩) (Y := ⟨assocRightMor⟩)
        (Path.Homotopic.Quotient.mk P)).app x 0 ≫ V.readAssocRight.hom.app x 0 =
      V.readAssocLeft.hom.app x 0 ≫ (α_ (x 0) (x 1) (x 2)).hom ≫
        eqToHom (assocRight_label x) := by
  obtain ⟨a, b, c, T, rfl⟩ : ∃ a b c T, x = Fin.cons a (Fin.cons b (Fin.cons c T)) :=
    ⟨x 0, x 1, x 2, Fin.elim0,
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))⟩
  rw [V.readAssocRight_top, V.readAssocLeft_top]
  have key : ∀ {Z₀ Z₁ D₀ D₁ E₀ E₁ F G H : A} (μ : Z₀ ⟶ Z₁) (t₁ : Z₁ ⟶ D₁) (c₁ : D₁ ⟶ E₁)
      (r₁ : E₁ ⟶ H) (t₀ : Z₀ ⟶ D₀) (c₀ : D₀ ⟶ E₀) (M : E₀ ⟶ E₁) (r₀ : E₀ ⟶ F) (al : F ⟶ G)
      (e : G ⟶ H), μ ≫ t₁ ≫ c₁ = t₀ ≫ c₀ ≫ M → M ≫ r₁ = r₀ ≫ al ≫ e →
        μ ≫ t₁ ≫ c₁ ≫ r₁ = (t₀ ≫ c₀ ≫ r₀) ≫ al ≫ e := by
    intro Z₀ Z₁ D₀ D₁ E₀ E₁ F G H μ t₁ c₁ r₁ t₀ c₀ M r₀ al e h₁ h₂
    simp only [Category.assoc]
    rw [reassoc_of% h₁, h₂]
  refine key _ _ _ _ _ _ _ _ _ _ (val_map_motion (DiscMotion.assoc 0) P hP isTotal_assocLeftMor
    isTotal_assocRightMor (DiscMotion.assoc_zero whole) (DiscMotion.assoc_one whole)
    topDiscs_assocLeftMor topDiscs_assocRightMor _) ?_
  exact assoc_whole a b c T _ _ (assocRight_label (Fin.cons a (Fin.cons b (Fin.cons c T))))

end ValComparison

end FactorizationHomology.Bridge.HalfPlane

end
