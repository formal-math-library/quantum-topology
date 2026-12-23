/-
Readings of values at composites from readings of the factors.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.TopValues

/-!
# Readings of composites

A reading of the value at a morphism is an isomorphism with a functor of labels.  Coherent
comparisons read composites from readings of their factors; a generator in front acts as the
corresponding operation of the cocone, and read at the whole disc the multiplication is the
splitting of the whole disc.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.ValComparison.readComp`: the reading of a composite.

## Main results

* `ValComparison.readComp_inertAt`, `readComp_mergeAt`, `readComp_dropAt`: generators in front.
* `ValComparison.readComp_assoc`: associativity.
* `HalfPlane.mergeAt_top`: the multiplication at the whole disc.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {σ : DiscCocone k A A orientation} {ψ : σ.oneDisc whole ≅ 𝟭 A} {l m n p r : ℕ}

namespace ValComparison

variable (V : ValComparison σ ψ)

/-- The reading of a composite from readings of its factors. -/
def readComp {f : Mor l m} {g : Mor m n} {L : (Fin l → A) ⥤ (Fin m → A)}
    {M : (Fin m → A) ⥤ (Fin n → A)} (a : (Val σ l m).obj ⟨f⟩ ≅ L)
    (b : (Val σ m n).obj ⟨g⟩ ≅ M) : (Val σ l n).obj ⟨f.comp g⟩ ≅ L ⋙ M :=
  V.comp f g ≪≫ Functor.isoWhiskerRight a _ ≪≫ Functor.isoWhiskerLeft L b

/-- Its components. -/
theorem readComp_app {f : Mor l m} {g : Mor m n} {L : (Fin l → A) ⥤ (Fin m → A)}
    {M : (Fin m → A) ⥤ (Fin n → A)} (a : (Val σ l m).obj ⟨f⟩ ≅ L)
    (b : (Val σ m n).obj ⟨g⟩ ≅ M) (x : Fin l → A) :
    (V.readComp a b).hom.app x = (V.comp f g).hom.app x ≫
      ((Val σ m n).obj ⟨g⟩).map (a.hom.app x) ≫ b.hom.app (L.obj x) :=
  rfl

/-- A renumbering in front. -/
theorem readComp_inertAt (q : Fin l → Option (Fin m)) (h : Mor.IsInert q) {g : Mor m n}
    {M : (Fin m → A) ⥤ (Fin n → A)} (b : (Val σ m n).obj ⟨g⟩ ≅ M) (x : Fin l → A) :
    (V.readComp (inertAt σ ψ q h) b).hom.app x =
      ((inertIso σ q h).hom.app ⟨g⟩).app x ≫ b.hom.app ((inertLabel q h).obj x) := by
  rw [readComp_app, ← Category.assoc]
  exact congrArg (· ≫ _) (congr_app (V.comp_inert q h g) x)

/-- A splitting in front. -/
theorem readComp_mergeAt {g : Mor (r + 1) n} {M : (Fin (r + 1) → A) ⥤ (Fin n → A)}
    (b : (Val σ (r + 1) n).obj ⟨g⟩ ≅ M) (x : Fin (r + 2) → A) :
    (V.readComp (mergeAt σ ψ r) b).hom.app x =
      ((pairIso σ r).hom.app ⟨g⟩).app x ≫ b.hom.app ((DiscTuple.merge A r).obj x) := by
  rw [readComp_app, ← Category.assoc]
  exact congrArg (· ≫ _) (congr_app (V.comp_pair g) x)

/-- A forgetting in front. -/
theorem readComp_dropAt {g : Mor (r + 1) n} {M : (Fin (r + 1) → A) ⥤ (Fin n → A)}
    (b : (Val σ (r + 1) n).obj ⟨g⟩ ≅ M) (x : Fin r → A) :
    (V.readComp (dropAt σ ψ r) b).hom.app x =
      ((dropIso σ r).hom.app ⟨g⟩).app x ≫ b.hom.app ((DiscTuple.addUnit A r).obj x) := by
  rw [readComp_app, ← Category.assoc]
  exact congrArg (· ≫ _) (congr_app (V.comp_drop g) x)

/-- Readings of composites are associative. -/
theorem readComp_assoc {f : Mor l m} {g : Mor m n} {h : Mor n p}
    {L : (Fin l → A) ⥤ (Fin m → A)} {M : (Fin m → A) ⥤ (Fin n → A)}
    {N : (Fin n → A) ⥤ (Fin p → A)} (a : (Val σ l m).obj ⟨f⟩ ≅ L)
    (b : (Val σ m n).obj ⟨g⟩ ≅ M) (c : (Val σ n p).obj ⟨h⟩ ≅ N) (x : Fin l → A) :
    (V.readComp (V.readComp a b) c).hom.app x =
      eqToHom (congrArg (fun d => ((Val σ l p).obj ⟨d⟩).obj x) (Mor.comp_assoc f g h)) ≫
        (V.readComp a (V.readComp b c)).hom.app x := by
  have key := congr_app (V.assoc f g h) x
  simp only [NatTrans.comp_app, eqToHom_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.comp_id] at key
  have nat := (V.comp g h).hom.naturality (a.hom.app x)
  simp only [readComp_app, Functor.map_comp, Category.assoc]
  refine (reassoc_of% key) _ |>.trans ?_
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  exact ((reassoc_of% nat) _).symm

end ValComparison

/-- A generator followed by a comparison at the identity, one factor at a time. -/
theorem generator_app {C B : Type*} [Category C] [Category B] {ι : Type*} {P Q : C ⥤ (ι → B)}
    {L : C ⥤ (ι → B)} {J : (ι → B) ⥤ (ι → B)} (h : P = Q) (i : Q ≅ L ⋙ J) (j : J ≅ 𝟭 _)
    {a : P ≅ L} (ha : a = eqToIso h ≪≫ i ≪≫ Functor.isoWhiskerLeft L j ≪≫ Functor.rightUnitor L)
    (x : C) (z : ι) :
    a.hom.app x z = (eqToHom h).app x z ≫ i.hom.app x z ≫ j.hom.app (L.obj x) z ≫ 𝟙 _ := by
  subst ha
  rfl

variable (σ ψ) in
/-- The multiplication at the whole disc. -/
theorem mergeAt_top (x : Fin 2 → A) :
    ((mergeAt σ ψ 0).hom.app x 0 :
      ((Val σ 2 1).obj ⟨pairMor 0⟩).obj x 0 ⟶ x 0 ⊗ x 1) =
      (topIso σ (isTotal_ofConfig (DiscConfiguration.pair 0)) x).hom ≫
        (σ.value.cast (topDiscs_ofConfig _) rfl).hom ≫
        (DiscValue.fuseAt σ.fuse whole x).hom ≫
        (σ.value.cast rfl (eq_update_zero ((DiscTuple.merge A 0).obj x))).hom ≫
        ψ.hom.app (x 0 ⊗ x 1) := by
  have hc : IsTotal ((pairMor 0).comp (Mor.id 1)) :=
    IsTotal.comp (fun _ => rfl) isTotal_id
  have e₀ := eqToHom_topIso σ (Mor.comp_id (pairMor 0)).symm
    (isTotal_ofConfig (DiscConfiguration.pair 0)) hc x
  have e₁ := pairIso_top σ isTotal_id hc x
  have e₂ := idAt_top σ ψ ((DiscTuple.merge A 0).obj x)
  have hd : ∀ {e : DiscEmbeddings orientation 1} (he : e = whole)
      {Y : Fin 1 → A} (hY : (DiscTuple.merge A 0).obj x = Y)
      {d d₀ : DiscEmbeddings orientation 2} (hd₀ : d₀ = d)
      (hd : d = (DiscConfiguration.pair 0).precomp e)
      (hw : d₀ = (DiscConfiguration.pair 0).precomp whole),
      (σ.value.cast hd₀ rfl).hom ≫ (σ.value.cast hd rfl).hom ≫
          (DiscValue.fuseAt σ.fuse e x).hom ≫ (σ.value.cast he hY).hom =
        (σ.value.cast hw rfl).hom ≫ (DiscValue.fuseAt σ.fuse whole x).hom ≫
          (σ.value.cast rfl hY).hom := by
    intro e he Y hY d d₀ hd₀ hd hw
    subst he hY hd hd₀
    simp [DiscValue.cast]
  have key : ∀ {Z Z' D D' E E' F F' G H J : A} (c : Z ⟶ Z') (t' : Z' ⟶ D') (k₁ : D' ⟶ E)
      (u : E ⟶ F) (ti : F ⟶ G) (t₁ : G ⟶ F) (k' : F ⟶ H) (q : H ⟶ J) (t : Z ⟶ D) (k₀ : D ⟶ D')
      (k : D ⟶ E') (u' : E' ⟶ F') (k'' : F' ⟶ H), c ≫ t' = t ≫ k₀ → ti ≫ t₁ = 𝟙 F →
      k₀ ≫ k₁ ≫ u ≫ k' = k ≫ u' ≫ k'' →
      c ≫ (t' ≫ k₁ ≫ u ≫ ti) ≫ (t₁ ≫ k' ≫ q) ≫ 𝟙 J = t ≫ k ≫ u' ≫ k'' ≫ q := by
    intro Z Z' D D' E E' F F' G H J c t' k₁ u ti t₁ k' q t k₀ k u' k'' h₁ h₂ h₃
    simp only [Category.assoc, Category.comp_id]
    rw [reassoc_of% h₂, reassoc_of% h₁, reassoc_of% h₃]
  have g₀ := generator_app (a := mergeAt σ ψ 0)
    (congrArg (fun f => (Val σ (0 + 2) (0 + 1)).obj ⟨f⟩) (Mor.comp_id (pairMor 0)).symm)
    ((pairIso σ 0).app ⟨Mor.id (0 + 1)⟩) (idAt σ ψ (0 + 1)) rfl x 0
  have e₃ : ∀ {P Q : (Fin (0 + 2) → A) ⥤ (Fin (0 + 1) → A)} (h : P = Q)
      (h' : P.obj x = Q.obj x),
      (eqToHom h).app x 0 = eqToHom h' 0 := by
    intro P Q h h'
    subst h
    rfl
  refine g₀.trans ((congrArg₂ (· ≫ ·) (e₃ _ (congrArg (fun f =>
      ((Val σ (0 + 2) (0 + 1)).obj ⟨f⟩).obj x) (Mor.comp_id (pairMor 0)).symm))
    (congrArg₂ (· ≫ ·) e₁ (congrArg (· ≫ _) e₂))).trans ?_)
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ e₀ (Iso.inv_hom_id _) (hd topDiscs_id _ _ _ _)

end FactorizationHomology.Bridge.HalfPlane

end
