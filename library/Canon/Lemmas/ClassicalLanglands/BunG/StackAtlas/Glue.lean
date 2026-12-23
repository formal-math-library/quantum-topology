/-
Existence of objects of a stack over disjoint unions.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Disjoint

/-!
# Disjoint unions of objects

In a stack for a topology finer than the Zariski topology a family of objects glues to an object
over the disjoint union of their bases.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.Functor

open IsFiberedInGroupoids

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{u} 𝒳] {p : 𝒳 ⥤ Over B}
  {J : GrothendieckTopology (Over B)}

/-- **Disjoint unions of objects**: a family of objects of a stack has maps into one object that
present the base of this object as the disjoint union of their bases. -/
theorem exists_isDisjointCover (hp : p.IsStackInGroupoids J)
    (hJ : Scheme.zariskiTopology.over B ≤ J) {ι : Type u} (x : ι → 𝒳) :
    ∃ (a : 𝒳) (m : ∀ i, x i ⟶ a), IsDisjointCover fun i => (p.map (m i)).left := by
  have := hp.toIsFiberedInGroupoids
  let S : Over B := Over.mk (Sigma.desc fun i => (p.obj (x i)).hom)
  let inc (i : ι) : p.obj (x i) ⟶ S :=
    Over.homMk (Sigma.ι (fun i => (p.obj (x i)).left) i) (by simp [S])
  have hS : IsDisjointCover fun i => (inc i).left := isDisjointCover_sigmaι _
  have hincmono (i : ι) : Mono (inc i).left :=
    inferInstanceAs (Mono (Sigma.ι (fun i => (p.obj (x i)).left) i))
  let R : Sieve S := Sieve.ofArrows _ inc
  have hR : R ∈ Scheme.zariskiTopology.over B S := by
    refine (GrothendieckTopology.mem_over_iff _ _).2 ?_
    refine GrothendieckTopology.superset_covering _ ?_ (Scheme.Cover.mem_grothendieckTopology
      (P := @IsOpenImmersion) (Scheme.Cover.mkOfCovers _ _ (fun i => (inc i).left) hS.exists_mem
        hS.isOpenImmersion))
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact (Sieve.overEquiv_iff R _).2 ((Sieve.mem_ofArrows_iff _ _ _).2
      ⟨i, Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w (inc i)).symm),
        Over.OverMorphism.ext (Category.id_comp _).symm⟩)
  have := IsStackInGroupoids.isEquivalence_restriction (p := p) R (hJ _ hR)
  have hcase {Y : Over B} {i j : ι} (h : Y ⟶ p.obj (x i)) (h' : Y ⟶ p.obj (x j))
      (e : h ≫ inc i = h' ≫ inc j) : i = j ∨ IsEmpty Y.left :=
    or_iff_not_imp_left.2 fun hij => hS.isEmpty_of_ne (a := h.left) (b := h'.left)
      (congrArg (·.left) e) hij
  -- on every member of the sieve: an object with its maps to the given objects
  have hdat (Y : R.arrows.category) : ∃ (c : 𝒳) (e : p.obj c = Y.obj.left)
      (μ : ∀ (i : ι) (h : Y.obj.left ⟶ p.obj (x i)), h ≫ inc i = Y.obj.hom → (c ⟶ x i)),
      ∀ i h hh, p.map (μ i h hh) = eqToHom e ≫ h := by
    obtain ⟨i₀, h₀, e₀⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 Y.property
    have hex (i : ι) (h : Y.obj.left ⟶ p.obj (x i)) (hh : h ≫ inc i = Y.obj.hom) :
        ∃ m : restrict p (x i₀) h₀ ⟶ x i, p.map m = eqToHom (restrict_obj p _ _) ≫ h := by
      by_cases hi : i₀ = i
      · subst hi
        refine ⟨restrictMap p (x i₀) h₀, ?_⟩
        rw [map_restrictMap]
        exact congrArg (_ ≫ ·) (Over.OverMorphism.ext ((cancel_mono (inc i₀).left).1
          (congrArg (·.left) (e₀.symm.trans hh.symm))))
      · have : IsEmpty (p.obj (restrict p (x i₀) h₀)).left := by
          rw [restrict_obj]
          exact (hcase h₀ h (e₀.symm.trans hh.symm)).resolve_left hi
        exact ⟨(existsUnique_hom_of_isEmpty hp hJ (x i)).choose,
          Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)⟩
    choose μ hμ using hex
    exact ⟨_, restrict_obj p _ _, μ, hμ⟩
  choose F e μ hμ using hdat
  have hmap {Y Z : R.arrows.category} (f : Y ⟶ Z) :
      ∃! χ : F Y ⟶ F Z, p.map χ = eqToHom (e Y) ≫ f.hom.left ≫ eqToHom (e Z).symm ∧
        ∀ i (h : Z.obj.left ⟶ p.obj (x i)) (hh : h ≫ inc i = Z.obj.hom),
          χ ≫ μ Z i h hh = μ Y i (f.hom.left ≫ h)
            (by rw [Category.assoc, hh]; exact Over.w f.hom) := by
    obtain ⟨j, k, ek⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 Z.property
    obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ := existsUnique_lift (μ Z j k ek.symm)
      (μ Y j (f.hom.left ≫ k) (by rw [Category.assoc, ← ek]; exact Over.w f.hom))
      (eqToHom (e Y) ≫ f.hom.left ≫ eqToHom (e Z).symm) (by simp [hμ])
    refine ⟨χ, ⟨h₁, fun i h hh => ?_⟩, fun χ' ⟨h₁', h₂'⟩ => hu χ' ⟨h₁', h₂' j k ek.symm⟩⟩
    by_cases hij : i = j
    · subst hij
      obtain rfl : h = k := Over.OverMorphism.ext ((cancel_mono (inc i).left).1
        (congrArg (·.left) (hh.trans ek)))
      exact h₂
    · have : IsEmpty Z.obj.left.left := (hcase h k (hh.trans ek)).resolve_left hij
      have : IsEmpty (p.obj (F Y)).left := by
        rw [e]
        exact Function.isEmpty f.hom.left.left
      exact hom_eq_of_isEmpty hp hJ _ _
  choose χ hχ hχu using @hmap
  have hχ' {Y : R.arrows.category} {i : ι} {h h' : Y.obj.left ⟶ p.obj (x i)} (eh : h = h')
      (hh : h ≫ inc i = Y.obj.hom) : μ Y i h hh = μ Y i h' (eh ▸ hh) := by
    subst eh; rfl
  let D : R.arrows.category ⥤ 𝒳 :=
    { obj := F
      map := fun f => χ f
      map_id := fun Y => (hχu (𝟙 Y) (𝟙 (F Y)) ⟨by simp, fun i h hh => by
        rw [Category.id_comp]
        exact hχ' (Y := Y) (Category.id_comp h).symm hh⟩).symm
      map_comp := fun {X Y Z} f g => (hχu (f ≫ g) (χ f ≫ χ g)
        ⟨by simp [(hχ f).1, (hχ g).1], fun i h hh => by
          rw [Category.assoc, (hχ g).2 i h hh, (hχ f).2 i _ _]
          exact hχ' (Y := X) (Category.assoc _ _ _).symm _⟩).symm }
  let Φ : BasedFunctor (sieveBasedCategory R) (BasedCategory.ofFunctor p) :=
    { toFunctor := D
      w := Functor.ext (fun Y => e Y) fun Y Z f => (hχ f).1 }
  let G := (p.restrictionFunctor R).objPreimage Φ
  let α := (p.restrictionFunctor R).objObjPreimageIso Φ
  let g : Over S ⥤ 𝒳 := G.toFunctor
  have hw : g ⋙ p = Over.forget S := G.w
  have hobj (Y : Over S) : p.obj (g.obj Y) = Y.left := Functor.congr_obj hw Y
  let Y₀ (i : ι) : R.arrows.category := ⟨Over.mk (inc i), Sieve.ofArrows_mk _ _ i⟩
  let ν (i : ι) : F (Y₀ i) ⟶ x i := μ (Y₀ i) i (𝟙 _) (Category.id_comp _)
  have hν (i : ι) : IsIso (ν i) := by
    have : IsIso (p.map (ν i)) := by rw [hμ]; infer_instance
    exact isIso_of_isIso_map (p := p) _
  let β (i : ι) : F (Y₀ i) ⟶ g.obj (Y₀ i).obj := α.inv.toNatTrans.app (Y₀ i)
  have hβ (i : ι) : p.map (β i) = eqToHom ((e (Y₀ i)).trans (hobj (Y₀ i).obj).symm) := by
    have : p.IsHomLift (𝟙 (Y₀ i).obj.left) (β i) := α.inv.isHomLift' (Y₀ i)
    simpa using IsHomLift.fac' p (𝟙 (Y₀ i).obj.left) (β i)
  let toTop (i : ι) : (Y₀ i).obj ⟶ Over.mk (𝟙 S) := Over.homMk (inc i) (Category.comp_id _)
  let m (i : ι) : x i ⟶ g.obj (Over.mk (𝟙 S)) :=
    CategoryTheory.inv (ν i) ≫ β i ≫ g.map (toTop i)
  have hm (i : ι) : p.map (m i) = inc i ≫ eqToHom (hobj (Over.mk (𝟙 S))).symm := by
    have hg : p.map (g.map (toTop i)) = eqToHom (hobj _) ≫ inc i ≫
        eqToHom (hobj (Over.mk (𝟙 S))).symm := Functor.congr_hom hw (toTop i)
    simp [m, hβ, hg, ν, hμ]
  let σ : S.left ≅ (p.obj (g.obj (Over.mk (𝟙 S)))).left :=
    (Over.forget B).mapIso (eqToIso (hobj (Over.mk (𝟙 S))).symm)
  refine ⟨_, m, fun i => ?_, fun {i j a b} h => ?_, fun s => ?_⟩
  · rw [hm]
    have := hS.isOpenImmersion i
    exact IsOpenImmersion.comp (inc i).left σ.hom
  · refine hS.eq_of_mem (a := a) (b := b) (σ.hom.homeomorph.injective ?_)
    have hl (i : ι) : (p.map (m i)).left = (inc i).left ≫ σ.hom := by rw [hm]; rfl
    simpa [hl, Scheme.Hom.comp_apply] using h
  · obtain ⟨i, a, ha⟩ := hS.exists_mem (σ.inv s)
    refine ⟨i, a, ?_⟩
    rw [hm]
    change σ.hom ((inc i).left a) = s
    rw [ha, ← Scheme.Hom.comp_apply, σ.inv_hom_id]
    rfl

end CategoryTheory.Functor
