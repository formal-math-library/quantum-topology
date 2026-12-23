/-
Values at morphisms into one half plane that may forget, at numberings of the sources kept.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.ReadingComp

/-!
# Morphisms into one half plane at numberings

The value at a morphism into one half plane is the value of the cocone at any numbering of the
sources that are kept.  At such numberings precomposition with a renumbering is a cast, and
precomposition with a splitting or a forgetting is either the operation of the cocone or a cast,
and the comparisons at the generators are the comparison of the whole disc.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.numIso`: the value at a numbering.

## Main results

* `HalfPlane.inertIso_num`, `pairIso_num`, `pairIso_num_of_ne`, `dropIso_num`:
  the generators.
* `HalfPlane.inertAt_num`, `dropAt_top`: the comparisons at the generators.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  (σ : DiscCocone k A A orientation) {l m r s : ℕ}

/-- The value at a morphism into one half plane, at a numbering of the sources kept. -/
def numIso {f : Mor m 1} (ν : Fin s ≃ Fibre f.index 0) (x : Fin m → A) :
    ((Val σ m 1).obj ⟨f⟩).obj x 0 ≅ σ.value.obj (numbered ν (f.2 0)) fun i => x (ν i).1 :=
  (atNumbering σ ν (f.2 0) fun i : Fibre f.index 0 => x i.1).symm

/-- Equal morphisms have equal values at corresponding numberings. -/
theorem eqToHom_numIso {f f' : Mor m 1} (h : f = f') (ν : Fin s ≃ Fibre f.index 0)
    (ν' : Fin s ≃ Fibre f'.index 0) (hν : ∀ i, (ν i).1 = (ν' i).1) (x : Fin m → A) :
    eqToHom (congrArg (fun a => ((Val σ m 1).obj ⟨a⟩).obj x 0) h) ≫ (numIso σ ν' x).hom =
      (numIso σ ν x).hom ≫ (σ.value.cast (e := numbered ν (f.2 0)) (e' := numbered ν' (f'.2 0))
        (by
          subst h
          exact congrArg (fun ρ => numbered ρ (f.2 0)) (Equiv.ext fun i => Subtype.ext (hν i)))
        (funext fun i => congrArg x (hν i))).hom := by
  subst h
  obtain rfl : ν = ν' := Equiv.ext fun i => Subtype.ext (hν i)
  simp [DiscValue.cast]

/-- A comparison along a bijection, at corresponding numberings. -/
theorem reindex_num {K L : Type} [TopologicalSpace K] [DiscreteTopology K] [Finite K]
    [TopologicalSpace L] [DiscreteTopology L] [Finite L] (u : L ≃ K) (μ : Fin s ≃ L)
    (ν : Fin s ≃ K) (hu : ∀ i, u (μ i) = ν i) {e : Emb K} {e' : Emb L} {X : K → A} {X' : L → A}
    (he : e' = Emb.select u u.injective e) (hX : X' = X ∘ u) :
    (reindex σ u he hX).hom = (atNumbering σ μ e' X').inv ≫
      (σ.value.cast (e := numbered μ e') (e' := numbered ν e)
        (by subst he; exact congrArg (fun ρ => numbered ρ e) (Equiv.ext hu : μ.trans u = ν))
        (by subst hX; exact funext fun i => congrArg X (hu i))).hom ≫
      (atNumbering σ ν e X).hom := by
  obtain rfl : μ.trans u = ν := Equiv.ext hu
  exact (Iso.eq_inv_comp _).2 (congrArg Iso.hom (atNumbering_reindex σ u μ he hX))

/-- The discs after a renumbering, at corresponding numberings. -/
theorem numbered_inert (q : Fin l → Option (Fin m)) (h : Mor.IsInert q) {g : Mor m 1}
    (μ : Fin s ≃ Fibre ((Mor.inert q h).comp g).index 0) (ν : Fin s ≃ Fibre g.index 0)
    (hμ : ∀ i, q (μ i).1 = some (ν i).1) :
    numbered μ (((Mor.inert q h).comp g).2 0) = numbered ν (g.2 0) :=
  Emb.ext' fun i z =>
    (Mor.disc_comp (Mor.inert q h) g (hμ i) (ν i).2 (μ i).2 z).trans
      (congrArg (g.disc (ν i).1 0 (ν i).2) (toDisc.apply_symm_apply z |>.trans
        (Subtype.ext (show (z : ℂ) = (z : ℂ) from rfl))))

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- The labels after a renumbering, at corresponding numberings. -/
theorem inertLabel_num (q : Fin l → Option (Fin m)) (h : Mor.IsInert q) {i : Fin l} {j : Fin m}
    (hij : q i = some j) (x : Fin l → A) : x i = (inertLabel q h).obj x j :=
  congrArg x ((h j).choose_spec.2 i hij)

/-- Renumbering before a morphism is a cast at corresponding numberings. -/
theorem inertIso_num (q : Fin l → Option (Fin m)) (h : Mor.IsInert q) {g : Mor m 1}
    (μ : Fin s ≃ Fibre ((Mor.inert q h).comp g).index 0) (ν : Fin s ≃ Fibre g.index 0)
    (hμ : ∀ i, q (μ i).1 = some (ν i).1) (x : Fin l → A) :
    (((inertIso σ q h).hom.app ⟨g⟩).app x 0 :
      ((Val σ l 1).obj ⟨(Mor.inert q h).comp g⟩).obj x 0 ⟶
        ((Val σ m 1).obj ⟨g⟩).obj ((inertLabel q h).obj x) 0) =
      (numIso σ μ x).hom ≫ (σ.value.cast (numbered_inert q h μ ν hμ)
        (funext fun i => inertLabel_num q h (hμ i) x)).hom ≫ (numIso σ ν _).inv := by
  obtain ⟨p, G⟩ := g
  rw [inertIso_hom_app]
  exact reindex_num σ (inertEquiv q h p 0) μ ν
    (fun i => congrArg Sigma.fst (Mor.mid_eq (p := q) (q := p) (x := 0) (μ i) (hμ i) (ν i).2))
    _ _

/-- Splitting in front, in the target of the split disc, is the splitting of the cocone. -/
theorem pairIso_num {g : Mor (r + 1) 1} (h₀ : g.index 0 = some 0)
    (ν : Fin s ≃ {j : Fin r // g.index j.succ = some 0}) (x : Fin (r + 2) → A) :
    (((pairIso σ r).hom.app ⟨g⟩).app x 0 :
      ((Val σ (r + 2) 1).obj ⟨(pairMor r).comp g⟩).obj x 0 ⟶
        ((Val σ (r + 1) 1).obj ⟨g⟩).obj ((DiscTuple.merge A r).obj x) 0) =
      (numIso σ (f := (pairMor r).comp g) (pairNumbering r g.index 0 h₀ ν) x).hom ≫
        (σ.value.cast (compAt_pair r g.index 0 h₀ ν g.2) rfl).hom ≫
        (DiscValue.fuseAt σ.fuse (numbered (firstNumbering r g.index 0 h₀ ν) (g.2 0))
          fun i => x (pairNumbering r g.index 0 h₀ ν i).1).hom ≫
        (σ.value.cast rfl (pairLabel_eq r g.index 0 h₀ ν x)).hom ≫
        (numIso σ (firstNumbering r g.index 0 h₀ ν) _).inv := by
  obtain ⟨q, G⟩ := g
  rw [pairIso_hom_app, pairCell_pos σ r q 0 h₀ ν G x]
  rfl

/-- Splitting in front, away from the split disc, is a cast. -/
theorem pairIso_num_of_ne {g : Mor (r + 1) 1} (h₀ : ¬g.index 0 = some 0)
    (μ : Fin s ≃ Fibre ((pairMor r).comp g).index 0) (ν : Fin s ≃ Fibre g.index 0)
    (hμ : ∀ i, (μ i).1 = (ν i).1.succ) (x : Fin (r + 2) → A)
    (hd : numbered μ (((pairMor r).comp g).2 0) = numbered ν (g.2 0))
    (hX : (fun i => x (μ i).1) = fun i => (DiscTuple.merge A r).obj x (ν i).1) :
    (((pairIso σ r).hom.app ⟨g⟩).app x 0 :
      ((Val σ (r + 2) 1).obj ⟨(pairMor r).comp g⟩).obj x 0 ⟶
        ((Val σ (r + 1) 1).obj ⟨g⟩).obj ((DiscTuple.merge A r).obj x) 0) =
      (numIso σ μ x).hom ≫ (σ.value.cast hd hX).hom ≫ (numIso σ ν _).inv := by
  obtain ⟨q, G⟩ := g
  rw [pairIso_hom_app, pairCell_neg σ r q 0 h₀ G x]
  refine reindex_num σ (pairEquiv r q 0 h₀) μ ν (fun i => Subtype.ext ?_) _ _
  exact Fin.succ_injective _ ((congrArg Fin.val ((congrArg (fun t : Fibre _ 0 => t.1)
    ((pairEquiv r q 0 h₀).symm_apply_apply (μ i))).trans (hμ i)) |> Fin.ext))

/-- Forgetting in front, in the target of the forgotten disc, is the unit of the cocone. -/
theorem dropIso_num {g : Mor (r + 1) 1} (h₀ : g.index 0 = some 0)
    (ν : Fin s ≃ {j : Fin r // g.index j.succ = some 0}) (x : Fin r → A) :
    (((dropIso σ r).hom.app ⟨g⟩).app x 0 :
      ((Val σ r 1).obj ⟨(dropMor r).comp g⟩).obj x 0 ⟶
        ((Val σ (r + 1) 1).obj ⟨g⟩).obj ((DiscTuple.addUnit A r).obj x) 0) =
      (numIso σ (f := (dropMor r).comp g) (dropNumbering r g.index 0 ν) x).hom ≫
        (σ.value.cast (compAt_drop r g.index 0 h₀ ν g.2) rfl).hom ≫
        (DiscValue.unitAt σ.unit (numbered (firstNumbering r g.index 0 h₀ ν) (g.2 0))
          fun i => x (dropNumbering r g.index 0 ν i).1).hom ≫
        (σ.value.cast rfl (dropLabel_eq r g.index 0 h₀ ν x)).hom ≫
        (numIso σ (firstNumbering r g.index 0 h₀ ν) _).inv := by
  obtain ⟨q, G⟩ := g
  rw [dropIso_hom_app, dropCell_pos σ r q 0 h₀ ν G x]
  rfl

variable (ψ : σ.oneDisc whole ≅ 𝟭 A)

/-- A comparison at a generator through the identity of the whole disc. -/
theorem atGenerator_top {f : Mor m 1} {L : (Fin m → A) ⥤ (Fin 1 → A)}
    (t : (Val σ m 1).obj ⟨f.comp (Mor.id 1)⟩ ⟶ L ⋙ (Val σ 1 1).obj ⟨Mor.id 1⟩)
    (ν : Fin s ≃ Fibre f.index 0) (μ : Fin s ≃ Fibre (f.comp (Mor.id 1)).index 0)
    (hνμ : ∀ i, (ν i).1 = (μ i).1) (x : Fin m → A)
    {d : DiscEmbeddings orientation s} {X : Fin s → A} (hd : numbered ν (f.2 0) = d)
    (hX : (fun i => x (ν i).1) = X) (hd' : numbered μ ((f.comp (Mor.id 1)).2 0) = d)
    (hX' : (fun i => x (μ i).1) = X) (o : σ.value.obj d X ⟶ σ.value.obj whole (L.obj x))
    (ht : t.app x 0 = (numIso σ μ x).hom ≫ (σ.value.cast hd' hX').hom ≫ o ≫
      (σ.value.cast topDiscs_id.symm rfl).hom ≫ (topIso σ isTotal_id (L.obj x)).inv) :
    (eqToHom (congrArg (fun a => (Val σ m 1).obj ⟨a⟩) (Mor.comp_id f).symm) :
        (Val σ m 1).obj ⟨f⟩ ⟶ (Val σ m 1).obj ⟨f.comp (Mor.id 1)⟩).app x 0 ≫
      t.app x 0 ≫ (idAt σ ψ 1).hom.app (L.obj x) 0 ≫ 𝟙 _ =
    (numIso σ ν x).hom ≫ (σ.value.cast hd hX).hom ≫ o ≫
      (σ.value.cast rfl (eq_update_zero (L.obj x))).hom ≫ ψ.hom.app (L.obj x 0) := by
  have e₃ : (eqToHom (congrArg (fun a => (Val σ m 1).obj ⟨a⟩) (Mor.comp_id f).symm) :
      (Val σ m 1).obj ⟨f⟩ ⟶ (Val σ m 1).obj ⟨f.comp (Mor.id 1)⟩).app x 0 =
      eqToHom (congrArg (fun a => ((Val σ m 1).obj ⟨a⟩).obj x 0) (Mor.comp_id f).symm) := by
    generalize (Mor.comp_id f).symm = e
    revert e
    generalize f.comp (Mor.id 1) = f'
    rintro rfl
    rfl
  have hc : ∀ {a b c : DiscEmbeddings orientation s} {Y Y' Y'' : Fin s → A} (h₁ : a = b)
      (g₁ : Y = Y') (h₂ : b = c) (g₂ : Y' = Y''),
      (σ.value.cast h₁ g₁).hom ≫ (σ.value.cast h₂ g₂).hom =
        (σ.value.cast (h₁.trans h₂) (g₁.trans g₂)).hom :=
    fun h₁ g₁ h₂ g₂ => congrArg Iso.hom (σ.cast_trans h₁ g₁ h₂ g₂)
  have hw : ∀ {e e' : DiscEmbeddings orientation 1} (he : e = e') {Y : Fin 1 → A}
      {Y' : Fin 1 → A} (hY : Y = Y') {Z : A} (p : σ.value.obj e' Y' ⟶ Z),
      (σ.value.cast he.symm rfl).hom ≫ (σ.value.cast he hY).hom ≫ p =
        (σ.value.cast rfl hY).hom ≫ p := by
    intro e e' he Y Y' hY Z p
    subst he
    simp [DiscValue.cast]
  rw [e₃, ht, idAt_top, Category.comp_id]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (eqToHom_numIso σ (Mor.comp_id f).symm ν μ hνμ x)]
  refine congrArg (_ ≫ ·) (((reassoc_of% (hc _ _ hd' hX')) _).trans ?_)
  exact congrArg (_ ≫ ·) (congrArg (o ≫ ·) (hw topDiscs_id _ _))

/-- The value at a renumbering into one half plane, at the numbering of the source kept. -/
theorem inertAt_num (q : Fin l → Option (Fin 1)) (h : Mor.IsInert q)
    (ν : Fin 1 ≃ Fibre (Mor.inert q h).index 0) (x : Fin l → A)
    (hd : numbered ν ((Mor.inert q h).2 0) = whole)
    (hX : (fun i => x (ν i).1) = (inertLabel q h).obj x) :
    ((inertAt σ ψ q h).hom.app x 0 :
      ((Val σ l 1).obj ⟨Mor.inert q h⟩).obj x 0 ⟶ (inertLabel q h).obj x 0) =
      (numIso σ ν x).hom ≫ (σ.value.cast hd hX).hom ≫
        (σ.value.cast rfl (eq_update_zero ((inertLabel q h).obj x))).hom ≫ ψ.hom.app _ := by
  have hν : ∀ i, q (ν i).1 = some i := fun i =>
    (ν i).2.trans (congrArg some (Subsingleton.elim _ _))
  let μ : Fin 1 ≃ Fibre ((Mor.inert q h).comp (Mor.id 1)).index 0 :=
    ν.trans (Equiv.subtypeEquivRight fun i => by
      show q i = some 0 ↔ (q i).bind some = some 0
      cases q i <;> rfl)
  have key := atGenerator_top σ ψ ((inertIso σ q h).hom.app ⟨Mor.id 1⟩) ν μ (fun _ => rfl) x hd
    hX ((numbered_inert q h μ (totalNumbering isTotal_id) hν).trans topDiscs_id)
    (funext fun i => inertLabel_num q h (hν i) x) (𝟙 _) ?_
  · refine Eq.trans key ?_
    simp only [Category.id_comp]
  · refine (inertIso_num σ q h μ (totalNumbering isTotal_id) hν x).trans (congrArg (_ ≫ ·) ?_)
    rw [Category.id_comp]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (congrArg Iso.hom (σ.cast_trans _ _ _ _))) |>.symm

/-- The value at forgetting the one disc, at the whole disc. -/
theorem dropAt_top (x : Fin 0 → A) :
    ((dropAt σ ψ 0).hom.app x 0 : ((Val σ 0 1).obj ⟨dropMor 0⟩).obj x 0 ⟶ 𝟙_ A) =
      (topIso σ (isTotal_ofConfig (DiscConfiguration.drop 0)) x).hom ≫
        (σ.value.cast (topDiscs_ofConfig _) rfl).hom ≫
        (DiscValue.unitAt σ.unit whole x).hom ≫
        (σ.value.cast rfl (eq_update_zero ((DiscTuple.addUnit A 0).obj x))).hom ≫
        ψ.hom.app (𝟙_ A) := by
  have hc : IsTotal ((dropMor 0).comp (Mor.id 1)) :=
    IsTotal.comp (fun i => i.elim0) isTotal_id
  have e₀ := eqToHom_topIso σ (Mor.comp_id (dropMor 0)).symm
    (isTotal_ofConfig (DiscConfiguration.drop 0)) hc x
  have e₁ := dropIso_top σ isTotal_id hc x
  have e₂ := idAt_top σ ψ ((DiscTuple.addUnit A 0).obj x)
  have hd : ∀ {e : DiscEmbeddings orientation 1} (he : e = whole)
      {Y : Fin 1 → A} (hY : (DiscTuple.addUnit A 0).obj x = Y)
      {d d₀ : DiscEmbeddings orientation 0} (hd₀ : d₀ = d)
      (hd : d = (DiscConfiguration.drop 0).precomp e)
      (hw : d₀ = (DiscConfiguration.drop 0).precomp whole),
      (σ.value.cast hd₀ rfl).hom ≫ (σ.value.cast hd rfl).hom ≫
          (DiscValue.unitAt σ.unit e x).hom ≫ (σ.value.cast he hY).hom =
        (σ.value.cast hw rfl).hom ≫ (DiscValue.unitAt σ.unit whole x).hom ≫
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
  have g₀ := generator_app (a := dropAt σ ψ 0)
    (congrArg (fun f => (Val σ 0 (0 + 1)).obj ⟨f⟩) (Mor.comp_id (dropMor 0)).symm)
    ((dropIso σ 0).app ⟨Mor.id (0 + 1)⟩) (idAt σ ψ (0 + 1)) rfl x 0
  have e₃ : ∀ {P Q : (Fin 0 → A) ⥤ (Fin (0 + 1) → A)} (h : P = Q)
      (h' : P.obj x = Q.obj x),
      (eqToHom h).app x 0 = eqToHom h' 0 := by
    intro P Q h h'
    subst h
    rfl
  refine g₀.trans ((congrArg₂ (· ≫ ·) (e₃ _ (congrArg (fun f =>
      ((Val σ 0 (0 + 1)).obj ⟨f⟩).obj x) (Mor.comp_id (dropMor 0)).symm))
    (congrArg₂ (· ≫ ·) e₁ (congrArg (· ≫ _) e₂))).trans ?_)
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ e₀ (Iso.inv_hom_id _) (hd topDiscs_id _ _ _ _)

end FactorizationHomology.Bridge.HalfPlane

end
