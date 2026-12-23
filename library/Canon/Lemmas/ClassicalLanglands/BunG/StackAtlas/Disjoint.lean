/-
Objects of a stack over disjoint unions of schemes.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Lifts
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# Objects over disjoint unions

In a stack for a topology finer than the Zariski topology an object over the empty scheme has
exactly one map to every object, and an object over a disjoint union of schemes is the coproduct
of its restrictions to the pieces.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.Functor

open IsFiberedInGroupoids

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{u} 𝒳] {p : 𝒳 ⥤ Over B}

/-- Open immersions with pairwise disjoint images that cover their common target. -/
structure IsDisjointCover {ι : Type u} {S : Scheme.{u}} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ S) : Prop where
  isOpenImmersion (i : ι) : IsOpenImmersion (f i)
  eq_of_mem {i j : ι} {a : U i} {b : U j} : f i a = f j b → i = j
  exists_mem (s : S) : ∃ i a, f i a = s

theorem IsDisjointCover.isEmpty_of_ne {ι : Type u} {S : Scheme.{u}} {U : ι → Scheme.{u}}
    {f : ∀ i, U i ⟶ S} (hf : IsDisjointCover f) {Z : Scheme.{u}} {i j : ι} {a : Z ⟶ U i}
    {b : Z ⟶ U j} (h : a ≫ f i = b ≫ f j) (hij : i ≠ j) : IsEmpty Z :=
  ⟨fun z => hij (hf.eq_of_mem (a := a z) (b := b z)
    (by rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]))⟩

/-- The inclusions of the pieces cover their disjoint union. -/
theorem isDisjointCover_sigmaι {ι : Type u} (U : ι → Scheme.{u}) :
    IsDisjointCover fun i => Sigma.ι U i where
  isOpenImmersion _ := inferInstance
  eq_of_mem {i j a b} h := by
    by_contra hij
    exact (disjoint_opensRange_sigmaι U i j hij).le_bot
      (show Sigma.ι U i a ∈ (Sigma.ι U i).opensRange ⊓ (Sigma.ι U j).opensRange from
        ⟨⟨a, rfl⟩, ⟨b, h.symm⟩⟩)
  exists_mem s := ⟨_, (sigmaOpenCover U).covers s⟩

/-- The restrictions of a disjoint cover of the target to a test scheme. -/
theorem IsDisjointCover.pullback {ι : Type u} {S : Scheme.{u}} {U : ι → Scheme.{u}}
    {f : ∀ i, U i ⟶ S} (hf : IsDisjointCover f) {T : Scheme.{u}} (g : T ⟶ S) :
    IsDisjointCover fun i => pullback.fst g (f i) where
  isOpenImmersion i := by
    have := hf.isOpenImmersion i
    infer_instance
  eq_of_mem {i j a b} h := hf.eq_of_mem (a := pullback.snd g (f i) a) (b := pullback.snd g (f j) b)
    (by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← pullback.condition,
      ← pullback.condition, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h])
  exists_mem t := by
    obtain ⟨i, a, ha⟩ := hf.exists_mem (g t)
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback t a ha.symm
    exact ⟨i, z, hz⟩

variable {J : GrothendieckTopology (Over B)}

/-- An object over the empty scheme has exactly one map to every object. -/
theorem existsUnique_hom_of_isEmpty (hp : p.IsStackInGroupoids J)
    (hJ : Scheme.zariskiTopology.over B ≤ J) {a : 𝒳} [IsEmpty (p.obj a).left] (b : 𝒳) :
    ∃! _φ : a ⟶ b, True := by
  have hR : (⊥ : Sieve (p.obj a)) ∈ Scheme.zariskiTopology.over B (p.obj a) := by
    refine (GrothendieckTopology.mem_over_iff _ _).2 ?_
    exact GrothendieckTopology.superset_covering _ bot_le
      (Scheme.bot_mem_grothendieckTopology (p.obj a).left)
  obtain ⟨φ, -, h⟩ := IsStackInGroupoids.existsUnique_hom (p := p) (a := a) (b := b) ⊥ (hJ _ hR)
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _ ⊥ hR)
    (fun _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
  exact ⟨φ, trivial, fun φ' _ => h φ' fun _ _ h => False.elim h⟩

/-- Two maps from an object over the empty scheme are equal. -/
theorem hom_eq_of_isEmpty (hp : p.IsStackInGroupoids J) (hJ : Scheme.zariskiTopology.over B ≤ J)
    {a b : 𝒳} [IsEmpty (p.obj a).left] (φ φ' : a ⟶ b) : φ = φ' :=
  (existsUnique_hom_of_isEmpty hp hJ b).unique trivial trivial

/-- A map over a monomorphism of schemes can be cancelled. -/
theorem hom_ext_of_mono [p.IsFiberedInGroupoids] {a b c : 𝒳} (h : b ⟶ c) [Mono (p.map h).left]
    {f g : a ⟶ b} (hh : f ≫ h = g ≫ h) : f = g := by
  refine hom_ext (p := p) h (Over.OverMorphism.ext ?_) hh
  rw [← cancel_mono (p.map h).left, ← Over.comp_left, ← Functor.map_comp, hh, Functor.map_comp,
    Over.comp_left]

/-- A map factors through a map over an open immersion if its image does. -/
theorem exists_lift_of_range_subset [p.IsFiberedInGroupoids] {a b c : 𝒳} (h : b ⟶ c)
    [IsOpenImmersion (p.map h).left] (k : a ⟶ c)
    (hk : Set.range (p.map k).left ⊆ Set.range (p.map h).left) : ∃ l : a ⟶ b, l ≫ h = k := by
  let g : p.obj a ⟶ p.obj b := Over.homMk (IsOpenImmersion.lift (p.map h).left (p.map k).left hk)
    (by rw [← Over.w (p.map h), IsOpenImmersion.lift_fac_assoc, Over.w])
  obtain ⟨l, ⟨-, hl⟩, -⟩ := existsUnique_lift h k g (Over.OverMorphism.ext (by simp [g]))
  exact ⟨l, hl⟩

/-- **Gluing over a disjoint union**: maps on the pieces of an object over a disjoint union come
from exactly one map. -/
theorem existsUnique_desc (hp : p.IsStackInGroupoids J) (hJ : Scheme.zariskiTopology.over B ≤ J)
    {ι : Type u} {a b : 𝒳} {x : ι → 𝒳} {m : ∀ i, x i ⟶ a}
    (hm : IsDisjointCover fun i => (p.map (m i)).left) (v : ∀ i, x i ⟶ b) :
    ∃! φ : a ⟶ b, ∀ i, m i ≫ φ = v i := by
  have := hp.toIsFiberedInGroupoids
  have := fun i => hm.isOpenImmersion i
  let R₀ : Sieve (p.obj a).left := Sieve.ofArrows _ fun i => (p.map (m i)).left
  let R : Sieve (p.obj a) := (Sieve.overEquiv (p.obj a)).symm R₀
  have hR₀ : R₀ ∈ Scheme.zariskiTopology (p.obj a).left := by
    exact Scheme.Cover.mem_grothendieckTopology (P := @IsOpenImmersion)
      (Scheme.Cover.mkOfCovers _ _ (fun i => (p.map (m i)).left) hm.exists_mem hm.isOpenImmersion)
  have hR : R ∈ Scheme.zariskiTopology.over B (p.obj a) :=
    GrothendieckTopology.overEquiv_symm_mem_over _ _ _ hR₀
  have hmem {c : 𝒳} (n : c ⟶ a) : R (p.map n) ↔ ∃ i, ∃ l : c ⟶ x i, l ≫ m i = n := by
    refine ⟨fun h => ?_, fun ⟨i, l, hl⟩ => ?_⟩
    · obtain ⟨i, q, hq⟩ := (Sieve.mem_ofArrows_iff _ _ _).1
        (show R₀ (p.map n).left from h)
      refine ⟨i, exists_lift_of_range_subset (p := p) (m i) n ?_⟩
      rw [hq]
      rintro _ ⟨z, rfl⟩
      exact ⟨q z, rfl⟩
    · show R₀ (p.map n).left
      exact (Sieve.mem_ofArrows_iff _ _ _).2 ⟨i, (p.map l).left,
        by rw [← Over.comp_left, ← Functor.map_comp, hl]⟩
  choose i l hl using fun (c : 𝒳) (n : c ⟶ a) (h : R (p.map n)) => (hmem n).1 h
  have huniq {c : 𝒳} {n : c ⟶ a} (h : R (p.map n)) (j : ι) (l' : c ⟶ x j) (hl' : l' ≫ m j = n) :
      l c n h ≫ v (i c n h) = l' ≫ v j := by
    by_cases e : i c n h = j
    · subst e
      exact congrArg (· ≫ v _) (hom_ext_of_mono (p := p) _ ((hl c n h).trans hl'.symm))
    · have : IsEmpty (p.obj c).left := hm.isEmpty_of_ne (a := (p.map (l c n h)).left)
        (b := (p.map l').left)
        (by rw [← Over.comp_left, ← Functor.map_comp, ← Over.comp_left, ← Functor.map_comp, hl,
          hl']) e
      exact hom_eq_of_isEmpty hp hJ _ _
  obtain ⟨φ, hφ, hφu⟩ := IsStackInGroupoids.existsUnique_hom (p := p) R (hJ _ hR)
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _ R hR)
    (fun c n h => l c n h ≫ v (i c n h))
    (fun c' c q n h h' => (huniq h' _ (q ≫ l c n h)
      (by rw [Category.assoc, hl])).trans (Category.assoc _ _ _))
  have hmi (j : ι) : R (p.map (m j)) := (hmem _).2 ⟨j, 𝟙 _, Category.id_comp _⟩
  refine ⟨φ, fun j => ?_, fun φ' hφ' => hφu φ' fun c n h => ?_⟩
  · rw [hφ _ (hmi j)]
    exact (huniq (hmi j) j (𝟙 _) (Category.id_comp _)).trans (Category.id_comp _)
  · rw [← hφ', ← Category.assoc, hl]

end CategoryTheory.Functor
