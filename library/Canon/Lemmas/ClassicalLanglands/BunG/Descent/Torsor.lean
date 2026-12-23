/-
Descent of torsors under affine groups.
-/
import Canon.ClassicalLanglands.TorsorMap
import Canon.Lemmas.AlgebraicGeometry.EffectiveDescent.Morphisms
import Canon.Lemmas.AlgebraicGeometry.EffectiveDescent.Properties
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra

/-!
# Descent of torsors

Torsors under a group affine over the base, given compatibly on the members of an fppf covering
sieve of `Y`, come from a torsor on `Y`: the total spaces descend because they are affine over
their bases, and the action is glued from the actions.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_descended`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MorphismProperty
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

open SieveDescent

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y : Over B} {R : Sieve Y.left}

set_option backward.isDefEq.respectTransparency.types false in
/-- Torsors on the members of a covering sieve with compatible maps over the maps of members come
from a torsor on the base. -/
theorem exists_descended [IsAffineHom G.hom] (hR : R ∈ Scheme.fppfTopology Y.left)
    (P : ∀ i : R.arrows.category, SchemeTorsor G (member i))
    (ν : ∀ {i j : R.arrows.category} (a : i ⟶ j), MapOver (memberMap a) (P i) (P j))
    (hid : ∀ i, (ν (𝟙 i)).hom = 𝟙 (P i).tot)
    (hcomp : ∀ {i j l : R.arrows.category} (a : i ⟶ j) (b : j ⟶ l),
      (ν (a ≫ b)).hom = (ν a).hom ≫ (ν b).hom) :
    ∃ (Q : SchemeTorsor G Y) (e : ∀ i, MapOver (memberι i) (P i) Q),
      ∀ {i j : R.arrows.category} (a : i ⟶ j), (ν a).hom ≫ (e j).hom = (e i).hom := by
  let F : R.arrows.category ⥤ Scheme.{u} :=
    { obj := fun i ↦ (P i).tot.left
      map := fun a ↦ (ν a).hom.left
      map_id := fun i ↦ congrArg (fun f ↦ f.left) (hid i)
      map_comp := fun a b ↦ congrArg (fun f ↦ f.left) (hcomp a b) }
  let p : F ⟶ R.arrows.diagram :=
    { app := fun i ↦ (P i).proj.left
      naturality := fun _ _ a ↦ congrArg (fun f ↦ f.left) (ν a).isPullback.w }
  have hp : p.Equifibered := fun _ _ a ↦ (ν a).isPullback.map (Over.forget B)
  have : ∀ i, IsAffineHom (component p i) := fun i ↦ (P i).isAffineHom_proj
  obtain ⟨S⟩ := exists_solution hp hR
  let tot : Over B := Over.mk (S.proj ≫ Y.hom)
  let π : tot ⟶ Y := Over.homMk S.proj rfl
  let e (i : R.arrows.category) : (P i).tot ⟶ tot :=
    Over.homMk (S.map i i.obj.hom (Category.comp_id _)) (by
      change _ ≫ S.proj ≫ Y.hom = _
      rw [← Category.assoc, (S.isPullback i i.obj.hom (Category.comp_id _)).w, Category.assoc]
      exact Over.w (P i).proj)
  have he : ∀ i, IsPullback (e i) (P i).proj π (memberι i) := fun i ↦
    IsPullback.of_map (Over.forget B) (Over.OverMorphism.ext
      (S.isPullback i i.obj.hom (Category.comp_id _)).w)
      (S.isPullback i i.obj.hom (Category.comp_id _))
  have hν : ∀ {i j : R.arrows.category} (a : i ⟶ j), (ν a).hom ≫ e j = e i := fun a ↦
    Over.OverMorphism.ext ((S.map_comp a _ _).trans (S.map_congr (Over.w a.hom) _ _))
  -- the pieces of `tot × G`
  let z (i : R.arrows.category) : (P i).tot ⊗ G ⟶ tot ⊗ G := lift (fst _ _ ≫ e i) (snd _ _)
  have hz : ∀ i, IsPullback (z i) (fst _ _ ≫ (P i).proj) (fst tot G ≫ π) (memberι i) :=
    fun i ↦ (isPullback_map_fst (e i) G).paste_vert (he i)
  have hv : ∀ {i j : R.arrows.category} (a : i ⟶ j) (v : (P i).tot ⊗ G ⟶ (P j).tot ⊗ G),
      v ≫ z j = z i → v ≫ fst _ _ ≫ (P j).proj = (fst _ _ ≫ (P i).proj) ≫ memberMap a →
      v = lift (fst _ _ ≫ (ν a).hom) (snd _ _) := fun {i j} a v h₁ h₂ ↦ by
    apply (hz j).hom_ext
    · rw [h₁, comp_lift]
      simp [z, hν a]
    · rw [h₂]
      simp [(ν a).isPullback.w]
  obtain ⟨act, hact, -⟩ := existsUnique_glue hR (fst tot G ≫ π) hz (fun i ↦ (P i).act ≫ e i)
    fun {i j} a v h₁ h₂ ↦ by
      rw [hv a v h₁ h₂, ← Category.assoc, ← (ν a).act_hom, Category.assoc, hν a]
  have hact_proj : act ≫ π = fst tot G ≫ π := hom_ext_of_isPullback hR _ hz fun i ↦ by
    rw [← Category.assoc, hact i, Category.assoc, (he i).w, reassoc_of% (P i).act_proj]
    simp [z, (he i).w]
  have hone : lift (𝟙 tot) 1 ≫ act = 𝟙 tot := hom_ext_of_isPullback hR π he fun i ↦ by
    rw [comp_lift_assoc, Category.comp_id, MonObj.comp_one,
      show lift (e i) 1 = lift (𝟙 (P i).tot) 1 ≫ z i by simp [z, comp_lift],
      Category.assoc, hact i, reassoc_of% (P i).action.act_one_point (𝟙 (P i).tot)]
  let z₂ (i : R.arrows.category) : ((P i).tot ⊗ G) ⊗ G ⟶ (tot ⊗ G) ⊗ G :=
    lift (fst _ _ ≫ z i) (snd _ _)
  have hz₂ : ∀ i, IsPullback (z₂ i) (fst _ _ ≫ fst _ _ ≫ (P i).proj)
      (fst (tot ⊗ G) G ≫ fst tot G ≫ π) (memberι i) :=
    fun i ↦ (isPullback_map_fst (z i) G).paste_vert (hz i)
  have hmul : lift (fst (tot ⊗ G) G ≫ fst tot G) ((fst _ _ ≫ snd _ _) * snd _ _) ≫ act =
      lift (fst (tot ⊗ G) G ≫ act) (snd _ _) ≫ act :=
    hom_ext_of_isPullback hR _ hz₂ fun i ↦ by
      have h₁ : z₂ i ≫ lift (fst (tot ⊗ G) G ≫ fst tot G) ((fst _ _ ≫ snd _ _) * snd _ _) =
          lift (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫ z i := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [z₂, z, MonObj.comp_mul]
      have h₂ : z₂ i ≫ lift (fst (tot ⊗ G) G ≫ act) (snd _ _) =
          lift (fst _ _ ≫ (P i).act) (snd _ _) ≫ z i := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [z₂, Category.assoc, lift_fst, lift_fst_assoc, hact i]
          simp [z]
        · simp [z₂, z]
      rw [reassoc_of% h₁, reassoc_of% h₂, hact i,
        reassoc_of% (P i).action.act_mul (fst ((P i).tot ⊗ G) G ≫ fst (P i).tot G)
          (fst _ _ ≫ snd _ _) (snd _ _)]
      congr 3
      rw [← comp_lift]
      simp
  let action : GrpObj.RightAction G tot := .ofPoints act
    (fun x ↦ by
      have := congrArg (x ≫ ·) hone
      simpa [comp_lift_assoc, MonObj.comp_one] using this)
    (fun x g h ↦ by
      have := congrArg (lift (lift x g) h ≫ ·) hmul
      simpa [comp_lift_assoc, MonObj.comp_mul] using this)
  have hpb : IsPullback act (fst tot G) π π := by
    refine ⟨⟨hact_proj⟩, ⟨?_⟩⟩
    have hex : ∀ s : PullbackCone π π,
        ∃! n : s.pt ⟶ tot ⊗ G, n ≫ act = s.fst ∧ n ≫ fst tot G = s.snd := fun s ↦ by
      let si (i : R.arrows.category) : Over B := Limits.pullback (s.snd ≫ π) (memberι i)
      have hs : ∀ i : R.arrows.category, IsPullback (Limits.pullback.fst (s.snd ≫ π) (memberι i))
          (Limits.pullback.snd (s.snd ≫ π) (memberι i)) (s.snd ≫ π) (memberι i) :=
        fun i ↦ IsPullback.of_hasPullback _ _
      let a (i : R.arrows.category) : si i ⟶ (P i).tot :=
        (he i).lift (Limits.pullback.fst _ _ ≫ s.fst) (Limits.pullback.snd _ _) (by
          rw [Category.assoc, s.condition, Limits.pullback.condition])
      let b (i : R.arrows.category) : si i ⟶ (P i).tot :=
        (he i).lift (Limits.pullback.fst _ _ ≫ s.snd) (Limits.pullback.snd _ _) (by
          rw [Category.assoc, Limits.pullback.condition])
      let k (i : R.arrows.category) : si i ⟶ (P i).tot ⊗ G :=
        (P i).isPullback.lift (a i) (b i) (by simp [a, b])
      obtain ⟨n, hn, -⟩ := existsUnique_glue hR (s.snd ≫ π) hs (fun i ↦ k i ≫ z i)
        fun {i j} c v h₁ h₂ ↦ by
          have : v ≫ k j = k i ≫ lift (fst _ _ ≫ (ν c).hom) (snd _ _) := by
            apply (P j).isPullback.hom_ext
            · rw [Category.assoc, Category.assoc, IsPullback.lift_fst, ← (ν c).act_hom,
                IsPullback.lift_fst_assoc]
              apply (he j).hom_ext
              · simp [a, hν, reassoc_of% h₁]
              · simp [a, (ν c).isPullback.w, h₂]
            · simp only [Category.assoc, lift_fst, k, IsPullback.lift_snd,
                IsPullback.lift_snd_assoc]
              apply (he j).hom_ext
              · simp [b, hν, reassoc_of% h₁]
              · simp [b, (ν c).isPullback.w, h₂]
          rw [← Category.assoc, this, Category.assoc]
          congr 1
          simp [z, comp_lift, hν]
      refine ⟨n, ⟨?_, ?_⟩, fun n' hn' ↦ ?_⟩
      · refine hom_ext_of_isPullback hR _ hs fun i ↦ ?_
        rw [← Category.assoc, hn i, Category.assoc, hact i]
        simp [k, a]
      · refine hom_ext_of_isPullback hR _ hs fun i ↦ ?_
        rw [← Category.assoc, hn i, Category.assoc]
        simp [z, k, b]
      · refine hom_ext_of_isPullback hR _ hs fun i ↦ ?_
        rw [hn i]
        let l : si i ⟶ (P i).tot ⊗ G :=
          (hz i).lift (Limits.pullback.fst _ _ ≫ n') (Limits.pullback.snd _ _) (by
            rw [Category.assoc, reassoc_of% hn'.2, Limits.pullback.condition])
        suffices l = k i by rw [← this, IsPullback.lift_fst]
        apply (P i).isPullback.hom_ext
        · apply (he i).hom_ext
          · simp only [Category.assoc, ← hact i, l, IsPullback.lift_fst_assoc, hn'.1]
            simp [k, a, hact i]
          · simp only [Category.assoc, (P i).act_proj, l, IsPullback.lift_snd]
            simp [k, b]
        · apply (he i).hom_ext
          · have : z i ≫ fst tot G = fst _ _ ≫ e i := lift_fst _ _
            simp only [Category.assoc, ← this, l, IsPullback.lift_fst_assoc, hn'.2]
            simp [k, b, z]
          · simp only [Category.assoc, l, IsPullback.lift_snd]
            simp [k, b]
    choose n hn hn' using hex
    exact PullbackCone.IsLimit.mk _ n (fun s ↦ (hn s).1) (fun s ↦ (hn s).2)
      fun s m h₁ h₂ ↦ hn' s m ⟨h₁, h₂⟩
  have hloc : ∀ (C : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget C]
      [C.DescendsAlong (@Surjective.{u} ⊓ @Flat.{u} ⊓ @QuasiCompact.{u})],
      (∀ i, C (P i).proj.left) → C S.proj := fun C _ _ h ↦
    of_forall_isPullback C hR S.proj fun i ↦
      ⟨_, _, _, S.isPullback i i.obj.hom (Category.comp_id _), h i⟩
  refine ⟨{ tot := tot
            proj := π
            action := action
            act_proj := hact_proj
            isPullback := hpb
            flat := hloc @Flat fun i ↦ (P i).flat
            surjective := hloc @Surjective fun i ↦ (P i).surjective
            locallyOfFinitePresentation :=
              hloc @LocallyOfFinitePresentation fun i ↦ (P i).locallyOfFinitePresentation },
    fun i ↦ ⟨e i, he i, (hact i).symm⟩, hν⟩

end AlgebraicGeometry.SchemeTorsor
