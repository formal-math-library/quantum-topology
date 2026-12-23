import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Universal arrows pass to retracts of functors

Let `f : D ⥤ C` be a retract of `g : D' ⥤ C'` through squares over retractions `i, p` of `C` and
`ρ, π` of `D`.  An arrow `φ : M ⟶ f G` gives `i φ : i M ⟶ g (ρ G)`, so if `i M` has a universal
arrow to `g` then the arrows from `M` to values of `f` are naturally a retract of the arrows out of
an object, and are corepresented by a splitting of an idempotent of it.  In the same way an arrow
pushed along a square stays universal when it does along a square of which this is a retract.

## Main results

* `CategoryTheory.Functor.IsUniversalArrowTo.exists_of_retract`: existence.
* `CategoryTheory.Functor.IsUniversalArrowTo.of_retract`: the criterion.
* `CategoryTheory.Functor.IsUniversalArrowTo.map_of_retract`: pushing along strict squares.
-/

namespace CategoryTheory.Functor.IsUniversalArrowTo

open Category

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  {f : D ⥤ C} {g : D' ⥤ C'} {ρ : D ⥤ D'} {π : D' ⥤ D} {i : C ⥤ C'} {p : C' ⥤ C}
  (e : f ⋙ i ≅ ρ ⋙ g) (e' : g ⋙ p ≅ π ⋙ f) (sC : i ⋙ p ≅ 𝟭 C) (sD : ρ ⋙ π ≅ 𝟭 D)
  (hcoh : ∀ G, p.map (e.hom.app G) ≫ e'.hom.app (ρ.obj G) ≫ f.map (sD.hom.app G) =
    sC.hom.app (f.obj G))

include hcoh in
/-- The image of a factorisation in the big square factors an arrow of the small one. -/
theorem retract_fac {M : C} {N' : D'} (η' : i.obj M ⟶ g.obj N') {G : D} (φ : M ⟶ f.obj G)
    (χ : N' ⟶ ρ.obj G) (hχ : η' ≫ g.map χ = i.map φ ≫ e.hom.app G) :
    (sC.inv.app M ≫ p.map η' ≫ e'.hom.app N') ≫ f.map (π.map χ ≫ sD.hom.app G) = φ := by
  have h₁ := e'.hom.naturality χ
  have h₂ := sC.hom.naturality φ
  dsimp at h₁ h₂
  rw [Functor.map_comp, assoc, assoc, ← reassoc_of% h₁, ← p.map_comp_assoc, hχ,
    Functor.map_comp_assoc, hcoh, h₂, Iso.inv_hom_id_app_assoc]

include hcoh in
/-- **Universal arrows to a retract of a functor exist** where they do to the functor. -/
theorem exists_of_retract [IsIdempotentComplete D] {M : C} {N' : D'}
    {η' : i.obj M ⟶ g.obj N'} (hη' : g.IsUniversalArrowTo η') :
    ∃ (N : D) (η : M ⟶ f.obj N), f.IsUniversalArrowTo η := by
  let η₁ : M ⟶ f.obj (π.obj N') := sC.inv.app M ≫ p.map η' ≫ e'.hom.app N'
  choose χ hχ using fun (G : D) (φ : M ⟶ f.obj G) => (hη' (ρ.obj G)).2 (i.map φ ≫ e.hom.app G)
  let s : ∀ {G : D}, (M ⟶ f.obj G) → (π.obj N' ⟶ G) := fun φ =>
    π.map (χ _ φ) ≫ sD.hom.app _
  have hs : ∀ {G : D} (φ : M ⟶ f.obj G), η₁ ≫ f.map (s φ) = φ := fun φ =>
    retract_fac e e' sC sD hcoh η' φ _ (hχ _ φ)
  have hnat : ∀ {G G' : D} (φ : M ⟶ f.obj G) (u : G ⟶ G'), s (φ ≫ f.map u) = s φ ≫ u := by
    intro G G' φ u
    have h : χ G' (φ ≫ f.map u) = χ G φ ≫ ρ.map u := by
      refine (hη' _).1 ((hχ _ _).trans ?_)
      have he := e.hom.naturality u
      dsimp at he
      simp only [Functor.map_comp, assoc, he]
      exact ((congrArg (· ≫ g.map (ρ.map u)) (hχ G φ)).trans (assoc _ _ _)).symm.trans (assoc _ _ _)
    have hn := sD.hom.naturality u
    dsimp at hn
    simp only [s, h, Functor.map_comp, assoc, hn]
  have hidem : s η₁ ≫ s η₁ = s η₁ := by rw [← hnat, hs]
  obtain ⟨N, j, r, hjr, hrj⟩ := IsIdempotentComplete.idempotents_split _ (s η₁) hidem
  refine ⟨N, η₁ ≫ f.map r, fun W => ⟨fun u u' huv => ?_, fun φ => ⟨j ≫ s φ, ?_⟩⟩⟩
  · have key : ∀ v : N ⟶ W, s ((η₁ ≫ f.map r) ≫ f.map v) = r ≫ v := fun v => by
      rw [assoc, ← Functor.map_comp, hnat, ← hrj]
      simp only [assoc, reassoc_of% hjr]
    have : Epi r := SplitEpi.epi ⟨j, hjr⟩
    exact (cancel_epi r).1 ((key u).symm.trans ((congrArg s huv).trans (key u')))
  · show (η₁ ≫ f.map r) ≫ f.map (j ≫ s φ) = φ
    rw [assoc, ← Functor.map_comp, ← assoc r j, hrj, ← hnat, hs, hs]

include hcoh in
/-- **Universality passes to retracts**: an arrow is universal when its image in the big square
has a universal arrow through which it factors back compatibly. -/
theorem of_retract {M : C} {N : D} (η : M ⟶ f.obj N) {N' : D'} {η' : i.obj M ⟶ g.obj N'}
    (hη' : g.IsUniversalArrowTo η') (d : N ⟶ π.obj N')
    (hd : η ≫ f.map d = sC.inv.app M ≫ p.map η' ≫ e'.hom.app N')
    (hid : ∀ a : N' ⟶ ρ.obj N, η' ≫ g.map a = i.map η ≫ e.hom.app N →
      d ≫ π.map a ≫ sD.hom.app N = 𝟙 N) : f.IsUniversalArrowTo η := by
  intro W
  obtain ⟨a, ha⟩ := (hη' (ρ.obj N)).2 (i.map η ≫ e.hom.app N)
  refine ⟨fun u u' huv => ?_, fun φ => ?_⟩
  · have key : ∀ v : N ⟶ W, η' ≫ g.map (a ≫ ρ.map v) = i.map (η ≫ f.map v) ≫ e.hom.app W := by
      intro v
      have he := e.hom.naturality v
      dsimp at he ha
      rw [Functor.map_comp, reassoc_of% ha, Functor.map_comp, assoc, he]
    have h₁ : a ≫ ρ.map u = a ≫ ρ.map u' :=
      (hη' _).1 ((key u).trans ((congrArg (fun t => i.map t ≫ e.hom.app W) huv).trans
        (key u').symm))
    have h₂ : ∀ v : N ⟶ W, d ≫ π.map (a ≫ ρ.map v) ≫ sD.hom.app W = v := fun v => by
      have hn := sD.hom.naturality v
      dsimp at hn
      rw [Functor.map_comp, assoc, hn, ← assoc (π.map a), ← assoc d, hid a ha, id_comp]
    rw [← h₂ u, h₁, h₂]
  · obtain ⟨χ, hχ⟩ := (hη' (ρ.obj W)).2 (i.map φ ≫ e.hom.app W)
    refine ⟨d ≫ π.map χ ≫ sD.hom.app W, ?_⟩
    show η ≫ f.map _ = φ
    rw [Functor.map_comp, ← assoc, hd]
    exact retract_fac e e' sC sD hcoh η' φ χ hχ

section

variable {C₂ D₂ C₂' D₂' : Type*} [Category* C₂] [Category* D₂] [Category* C₂'] [Category* D₂']
  {f₂ : D₂ ⥤ C₂} {g₂ : D₂' ⥤ C₂'} {ρ₂ : D₂ ⥤ D₂'} {π₂ : D₂' ⥤ D₂} {i₂ : C₂ ⥤ C₂'}
  {p₂ : C₂' ⥤ C₂} {v : C ⥤ C₂} {u : D ⥤ D₂} {v' : C' ⥤ C₂'} {u' : D' ⥤ D₂'}

/-- **Keeping universal arrows passes to retracts of squares**: in strictly commuting diagrams, if
a square keeps a universal arrow out of the image of an object then a square of which it is a
retract keeps the universal arrows out of the object. -/
theorem map_of_retract (h : f ⋙ i = ρ ⋙ g) (h' : g ⋙ p = π ⋙ f) (hC : i ⋙ p = 𝟭 C)
    (hD : ρ ⋙ π = 𝟭 D) (h₂ : f₂ ⋙ i₂ = ρ₂ ⋙ g₂) (h₂' : g₂ ⋙ p₂ = π₂ ⋙ f₂)
    (hC₂ : i₂ ⋙ p₂ = 𝟭 C₂) (hD₂ : ρ₂ ⋙ π₂ = 𝟭 D₂) (hsq : f ⋙ v = u ⋙ f₂)
    (hsq' : g ⋙ v' = u' ⋙ g₂) (hi : i ⋙ v' = v ⋙ i₂) (hp : p ⋙ v = v' ⋙ p₂)
    (hρ : ρ ⋙ u' = u ⋙ ρ₂) (hπ : π ⋙ u = u' ⋙ π₂) {M : C} {N : D} {η : M ⟶ f.obj N}
    (hη : f.IsUniversalArrowTo η) {N' : D'} {η' : i.obj M ⟶ g.obj N'}
    (hη' : g.IsUniversalArrowTo η')
    (hkept : g₂.IsUniversalArrowTo (v'.map η' ≫ eqToHom (congr_obj hsq' N'))) :
    f₂.IsUniversalArrowTo (v.map η ≫ eqToHom (congr_obj hsq N)) := by
  obtain ⟨d, hd⟩ := (hη (π.obj N')).2
    (eqToHom (congr_obj hC M).symm ≫ p.map η' ≫ eqToHom (congr_obj h' N'))
  obtain ⟨a, ha⟩ := (hη' (ρ.obj N)).2 (i.map η ≫ eqToHom (congr_obj h N))
  dsimp at hd ha
  have hda : d ≫ π.map a ≫ eqToHom (congr_obj hD N) = 𝟙 N := by
    refine (hη N).1 ?_
    have key := retract_fac (eqToIso h) (eqToIso h') (eqToIso hC) (eqToIso hD)
      (fun G => by simp [eqToHom_map]) η' η a (by simpa using ha)
    simp only [eqToIso.inv, eqToIso.hom, eqToHom_app, assoc] at key
    show η ≫ f.map _ = η ≫ f.map (𝟙 N)
    rw [f.map_comp, reassoc_of% hd, f.map_id, comp_id]
    exact key
  refine of_retract (eqToIso h₂) (eqToIso h₂') (eqToIso hC₂) (eqToIso hD₂)
    (fun G => by simp [eqToHom_map]) _
    (η' := eqToHom (congr_obj hi M).symm ≫ v'.map η' ≫ eqToHom (congr_obj hsq' N'))
    ((precomp_iff _ _).2 hkept) (u.map d ≫ eqToHom (congr_obj hπ N')) ?_ fun a₂ ha₂ => ?_
  · have hvf : v.map (f.map d) = eqToHom (congr_obj hsq N) ≫ f₂.map (u.map d) ≫
        eqToHom (congr_obj hsq (π.obj N')).symm := congr_hom hsq d
    have hvp : v.map (p.map η') = eqToHom (congr_obj hp (i.obj M)) ≫ p₂.map (v'.map η') ≫
        eqToHom (congr_obj hp (g.obj N')).symm := congr_hom hp η'
    have hdv := congrArg v.map hd
    simp only [Functor.map_comp, hvf, hvp, eqToHom_map, assoc] at hdv
    simp only [eqToIso.inv, eqToIso.hom, eqToHom_app, Functor.map_comp, eqToHom_map, assoc]
    simpa [eqToHom_map] using congrArg (· ≫ eqToHom ((congr_obj hsq (π.obj N')).trans
      (congrArg f₂.obj (congr_obj hπ N')))) hdv
  · have hva : v'.map (g.map a) = eqToHom (congr_obj hsq' N') ≫ g₂.map (u'.map a) ≫
        eqToHom (congr_obj hsq' (ρ.obj N)).symm := congr_hom hsq' a
    have hvi : v'.map (i.map η) = eqToHom (congr_obj hi M) ≫ i₂.map (v.map η) ≫
        eqToHom (congr_obj hi (f.obj N)).symm := congr_hom hi η
    have hua : π₂.map (u'.map a) = eqToHom (congr_obj hπ N').symm ≫ u.map (π.map a) ≫
        eqToHom (congr_obj hπ (ρ.obj N)) := congr_hom hπ.symm a
    have h₃ : a₂ = u'.map a ≫ eqToHom (congr_obj hρ N) := by
      refine ((precomp_iff _ _).2 hkept _).1 (ha₂.trans ?_)
      have hav := congrArg v'.map ha
      simp only [Functor.map_comp, hva, hvi, eqToHom_map, assoc] at hav
      simp only [eqToIso.hom, eqToHom_app, Functor.map_comp, eqToHom_map, assoc]
      simpa [eqToHom_map] using (congrArg (eqToHom (congr_obj hi M).symm ≫ · ≫
        eqToHom ((congr_obj hsq' (ρ.obj N)).trans (congrArg g₂.obj (congr_obj hρ N)))) hav).symm
    have := congrArg u.map hda
    simp only [Functor.map_comp, Functor.map_id, eqToHom_map] at this
    simp [h₃, hua, eqToHom_map, ← this]

end

end CategoryTheory.Functor.IsUniversalArrowTo
