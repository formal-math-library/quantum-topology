import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CornerUnit
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.KuennethArrows
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Transpose

/-!
# The corner carried to whiskering by a module

Let whiskering followed by a fixed arrow be fully faithful from one letter, and let a natural
endomorphism of the arrows at the module be, at the action, the image of the idempotent of a
retract with which composition is fully faithful. Then "whisker by the module, then compose with
the action" is bijective after that endomorphism.

## Main results

* `HigherFusion.existsUnique_comp_map_of_corner`: the argument for functors.
* `HigherFusion.rightCorner_app_comp`: the natural endomorphism of a unit at a composite.
* `HigherFusion.CompSpan.nonempty_whiskerAction_comp`: whiskering and acting keeps composition.
-/

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

section Category

variable {C D E H H₁ K : Type*} [Category C] [Category D] [Category E] [Category H] [Category H₁]
  [Category K]

/-- Bijectivity after a natural endomorphism passes along isomorphisms of functors. -/
theorem existsUnique_comp_map_of_iso {G G' : C ⥤ H} (i : G ≅ G') (ε : 𝟭 H ⟶ 𝟭 H)
    (h : ∀ (P Q : C) (g : G'.obj P ⟶ G'.obj Q),
      ∃! f : P ⟶ Q, ε.app (G'.obj P) ≫ G'.map f = ε.app (G'.obj P) ≫ g)
    {P Q : C} (g : G.obj P ⟶ G.obj Q) :
    ∃! f : P ⟶ Q, ε.app (G.obj P) ≫ G.map f = ε.app (G.obj P) ≫ g := by
  refine (existsUnique_congr fun f => ?_).2 (h P Q (i.inv.app P ≫ g ≫ i.hom.app Q))
  rw [← cancel_mono (i.hom.app Q), ← cancel_epi (i.inv.app P)]
  have n : ∀ {x : H} (u : G.obj P ⟶ x),
      i.inv.app P ≫ ε.app (G.obj P) ≫ u = ε.app (G'.obj P) ≫ i.inv.app P ≫ u := fun u =>
    (ε.naturality_assoc (i.inv.app P) u).trans rfl
  simp only [Category.assoc, n]
  rw [i.hom.naturality f, i.inv_hom_id_app_assoc]

/-- **The corner of a retract at a module.** -/
theorem existsUnique_comp_map_of_corner (Φ : C × D ⥤ E) (W : C ⥤ H₁) (U : D ⥤ K)
    (Ψ : H₁ × K ⥤ H) (T : E ⥤ H) [T.Full] [T.Faithful] (θ : Φ ⋙ T ≅ W.prod U ⋙ Ψ)
    (ε : 𝟭 H ⟶ 𝟭 H) {y y₀ : D} [(Prod.sectL C y₀ ⋙ Φ).Full] [(Prod.sectL C y₀ ⋙ Φ).Faithful]
    (i : y₀ ⟶ y) (r : y ⟶ y₀) (hir : i ≫ r = 𝟙 y₀) {a : K} (k : U.obj y ≅ a) (εa : a ⟶ a)
    (hk : U.map (r ≫ i) ≫ k.hom = k.hom ≫ εa)
    (hε : ∀ p : H₁, ε.app (Ψ.obj (p, a)) = Ψ.map (Prod.mkHom (𝟙 p) εa))
    {P Q : C} (g : (W ⋙ Prod.sectL H₁ a ⋙ Ψ).obj P ⟶ (W ⋙ Prod.sectL H₁ a ⋙ Ψ).obj Q) :
    ∃! f : P ⟶ Q, ε.app ((W ⋙ Prod.sectL H₁ a ⋙ Ψ).obj P) ≫ (W ⋙ Prod.sectL H₁ a ⋙ Ψ).map f =
      ε.app ((W ⋙ Prod.sectL H₁ a ⋙ Ψ).obj P) ≫ g := by
  let G := W ⋙ Prod.sectL H₁ a ⋙ Ψ
  let G' := Prod.sectL C y ⋙ Φ ⋙ T
  let s : G' ≅ G := NatIso.ofComponents
    (fun x => θ.app (x, y) ≪≫ Ψ.mapIso ((Iso.refl (W.obj x)).prod k)) fun {x x'} f => by
      change T.map (Φ.map (Prod.mkHom f (𝟙 y))) ≫
          θ.hom.app (x', y) ≫ Ψ.map (Prod.mkHom (𝟙 _) k.hom) =
        (θ.hom.app (x, y) ≫ Ψ.map (Prod.mkHom (𝟙 _) k.hom)) ≫ Ψ.map (Prod.mkHom (W.map f) (𝟙 a))
      have h := θ.hom.naturality (Prod.mkHom f (𝟙 y) : (x, y) ⟶ (x', y))
      simp only [Functor.comp_map] at h
      rw [reassoc_of% h, Category.assoc, ← Ψ.map_comp, ← Ψ.map_comp]
      exact congrArg (fun t => θ.hom.app (x, y) ≫ Ψ.map t) (Prod.ext (by simp) (by simp))
  refine existsUnique_comp_map_of_iso s.symm ε (fun P Q g => ?_) g
  -- at an object in the image the endomorphism is the idempotent of the retract
  have hε' : ∀ x, ε.app (T.obj (Φ.obj (x, y))) = T.map (Φ.map (Prod.mkHom (𝟙 x) (r ≫ i))) := by
    intro x
    have n := ε.naturality (s.hom.app x)
    change s.hom.app x ≫ ε.app (Ψ.obj (W.obj x, a)) = _ ≫ s.hom.app x at n
    refine (cancel_mono (s.hom.app x)).1 ?_
    rw [hε] at n
    refine n.symm.trans ?_
    change (θ.hom.app (x, y) ≫ Ψ.map (Prod.mkHom (𝟙 _) k.hom)) ≫ Ψ.map (Prod.mkHom (𝟙 _) εa) =
      T.map (Φ.map (Prod.mkHom (𝟙 x) (r ≫ i))) ≫ θ.hom.app (x, y) ≫
        Ψ.map (Prod.mkHom (𝟙 _) k.hom)
    have h := θ.hom.naturality (Prod.mkHom (𝟙 x) (r ≫ i) : (x, y) ⟶ (x, y))
    simp only [Functor.comp_map] at h
    rw [reassoc_of% h, Category.assoc, ← Ψ.map_comp, ← Ψ.map_comp]
    exact congrArg (fun t => θ.hom.app (x, y) ≫ Ψ.map t)
      (Prod.ext (by simp) (by simpa using hk.symm))
  let e : ∀ x, Φ.obj (x, y) ⟶ Φ.obj (x, y) := fun x => Φ.map (Prod.mkHom (𝟙 x) (r ≫ i))
  let g₀ : Φ.obj (P, y) ⟶ Φ.obj (Q, y) := T.preimage g
  have idem : ∀ x, e x ≫ e x = e x := fun x => by
    simp only [e, ← Φ.map_comp]
    exact congrArg Φ.map (Prod.ext (Category.id_comp _)
      (by simp [reassoc_of% hir]))
  have comm : e P ≫ g₀ = g₀ ≫ e Q := T.map_injective (by
    simp only [e, T.map_comp, ← hε']
    exact (ε.naturality (T.map g₀)).symm)
  obtain ⟨f, hf, huf⟩ := existsUnique_retract_corner Φ i r hir (e P ≫ g₀)
    (by change e P ≫ e P ≫ g₀ = _; rw [reassoc_of% idem P])
    (by change (e P ≫ g₀) ≫ e Q = _; rw [Category.assoc, ← comm, reassoc_of% idem P])
  have key : ∀ f : P ⟶ Q, ε.app (G'.obj P) ≫ G'.map f = ε.app (G'.obj P) ≫ g ↔
      Φ.map (Prod.mkHom f (r ≫ i)) = e P ≫ g₀ := fun f => by
    have h₀ : ε.app (G'.obj P) = T.map (e P) := hε' P
    rw [h₀]
    have cancel : ∀ {u v : Φ.obj (P, y) ⟶ Φ.obj (Q, y)}, T.map (e P) ≫ T.map u =
        T.map (e P) ≫ T.map v ↔ e P ≫ u = e P ≫ v := fun {u v} => by
      rw [← T.map_comp, ← T.map_comp, T.map_injective.eq_iff]
    refine (iff_of_eq (congrArg (T.map (e P) ≫ T.map (Φ.map (Prod.mkHom f (𝟙 y))) = T.map (e P) ≫ ·)
      (T.map_preimage g).symm)).trans (cancel.trans (iff_of_eq (congrArg (· = e P ≫ g₀) ?_)))
    exact (Φ.map_comp _ _).symm.trans (congrArg Φ.map (Prod.ext (Category.id_comp f)
      (Category.comp_id _)))
  exact ⟨f, (key f).2 hf, fun f' hf' => huf f' ((key f').1 hf')⟩

end Category

/-- **The natural endomorphism of a unit at a composite** is the composite with that at the last
arrow. -/
theorem rightCorner_app_comp {n : ℕ} {Y : NUpleSimplicialSpace.{v} (n + 2)}
    (hY : IsCompleteNFoldSegal Y) {a b c : Y.Obj} {d : hoCat (Y.homSpace c c)}
    (ρ : Prod.sectL _ d ⋙ compFunctor hY a c c ≅ 𝟭 _)
    (ρ' : Prod.sectL _ d ⋙ compFunctor hY b c c ≅ 𝟭 _) (e : d ⟶ d) (p : hoCat (Y.homSpace a b))
    (q : hoCat (Y.homSpace b c)) :
    (rightCorner ρ e).app ((compFunctor hY a b c).obj (p, q)) =
      (compFunctor hY a b c).map (Prod.mkHom (𝟙 p) ((rightCorner ρ' e).app q)) := by
  obtain ⟨α⟩ := nonempty_compFunctor_assoc hY (a := a) (b := b) (c := c) (d := c)
  let F := compFunctor hY a b c
  have h := α.inv.naturality
    (Prod.mkHom (𝟙 p) (Prod.mkHom (𝟙 q) e) : (p, q, d) ⟶ (p, q, d))
  change (compFunctor hY a c c).map (Prod.mkHom (F.map (Prod.mkHom (𝟙 p) (𝟙 q))) e) ≫
      α.inv.app (p, q, d) = α.inv.app (p, q, d) ≫
        F.map (Prod.mkHom (𝟙 p) ((compFunctor hY b c c).map (Prod.mkHom (𝟙 q) e))) at h
  rw [show F.map (Prod.mkHom (𝟙 p) (𝟙 q)) = 𝟙 (F.obj (p, q)) from F.map_id _] at h
  have key : ∀ {X Y₀ : hoCat (Y.homSpace a c)} {m : X ⟶ X} (j : X ≅ Y₀) {m' : Y₀ ⟶ Y₀}
      {w w' : Y₀ ≅ F.obj (p, q)}, w = w' → m ≫ j.hom = j.hom ≫ m' →
      (j ≪≫ w).inv ≫ m ≫ (j ≪≫ w).hom = w'.inv ≫ m' ≫ w'.hom := by
    rintro _ _ _ j _ w _ rfl hm
    simp [reassoc_of% hm]
  let i : (compFunctor hY a c c).obj (F.obj (p, q), d) ≅ F.obj (p, q) :=
    (α.app (p, q, d)).symm ≪≫ F.mapIso ((Iso.refl p).prod (ρ'.app q))
  rw [← eq_rightCorner_app ρ e i, ← eq_rightCorner_app ρ' e (ρ'.app q)]
  refine (key (α.app (p, q, d)).symm rfl h).trans ?_
  refine ((congrArg (_ ≫ ·) (F.map_comp _ _).symm).trans (F.map_comp _ _).symm).trans ?_
  exact congrArg F.map (Prod.ext (Category.id_comp _) rfl)

namespace CompSpan

variable {n : ℕ} {A B D : NUpleSimplicialSpace.{v} (n + 2)} (s : CompSpan A B D)
  (hD : IsCompleteNFoldSegal D) {a a' a'' : A.Obj} {b b' b'' : B.Obj} {d d' d'' c : D.Obj}

/-- **Whiskering and acting keeps composition**, naturally in both arrows. -/
theorem nonempty_whiskerAction_comp (τ : s.Point a b d) (τ' : s.Point a' b' d')
    (τ'' : s.Point a'' b'' d'') {k : hoCat (A.homSpace a a')} {k' : hoCat (A.homSpace a' a'')}
    {k'' : hoCat (A.homSpace a a'')}
    (i : (compFunctor s.isPairSpan.fst_complete a a' a'').obj (k, k') ≅ k'')
    (e : hoCat (D.homSpace d'' c)) :
    Nonempty (compFunctor s.isPairSpan.snd_complete b b' b'' ⋙
        (s.whiskerFst τ τ'' k'' ⋙ compRight hD d e) ≅
      (s.whiskerFst τ τ' k).prod (s.whiskerFst τ' τ'' k' ⋙ compRight hD d' e) ⋙
        compFunctor hD d d' c) := by
  obtain ⟨I⟩ := nonempty_whiskerFst_prod s hD τ τ' τ'' i
  obtain ⟨α⟩ := nonempty_compFunctor_assoc hD (a := d) (b := d') (c := d'') (d := c)
  let W := (s.whiskerFst τ τ' k).prod (s.whiskerFst τ' τ'' k')
  let S := W ⋙ (𝟭 _).prod (Prod.sectL (hoCat (D.homSpace d' d'')) e)
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight I.symm _ ≪≫
    (NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm :
      (W ⋙ compFunctor hD d d' d'') ⋙ compRight hD d e ≅
        S ⋙ prod.inverseAssociator _ _ _ ⋙ (compFunctor hD d d' d'').prod (𝟭 _) ⋙
          compFunctor hD d d'' c) ≪≫ Functor.isoWhiskerLeft S α.symm ≪≫
    (NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm :
      S ⋙ (𝟭 _).prod (compFunctor hD d' d'' c) ⋙ compFunctor hD d d' c ≅
        (s.whiskerFst τ τ' k).prod (s.whiskerFst τ' τ'' k' ⋙ compRight hD d' e) ⋙
          compFunctor hD d d' c)⟩

end CompSpan

end HigherFusion

end
