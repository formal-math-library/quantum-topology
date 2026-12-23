/-
The presheaf of a fibre product with an object of a stack is a Zariski sheaf.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Presheaf
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# The presheaf of a fibre product is a Zariski sheaf

In a stack for a topology finer than the Zariski topology, maps into an object glue along open
covers, so the presheaf of the fibre product of two objects is a Zariski sheaf.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace CategoryTheory.Functor

open IsFiberedInGroupoids

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{u} 𝒳] {p : 𝒳 ⥤ Over B}
  [p.IsFiberedInGroupoids]

/-- In a stack for a topology finer than the Zariski topology the presheaf of a fibre product is a
Zariski sheaf. -/
theorem isSheaf_homPresheaf {J : GrothendieckTopology (Over B)} (hp : p.IsStackInGroupoids J)
    (hJ : Scheme.zariskiTopology.over B ≤ J) (x t : 𝒳) :
    Presieve.IsSheaf (Scheme.zariskiTopology.over (p.obj t).left) (homPresheaf p x t) := by
  intro Y₀ R hR s hs
  let a := baseRestrict p t Y₀
  let σ : (p.obj a).left ⟶ Y₀.left := (pullBase p t Y₀).left
  let R₀ : Sieve Y₀.left := Sieve.overEquiv Y₀ R
  let R' : Sieve (p.obj a) := (Sieve.overEquiv (p.obj a)).symm (R₀.pullback σ)
  have hR' : R' ∈ Scheme.zariskiTopology.over B (p.obj a) :=
    GrothendieckTopology.overEquiv_symm_mem_over _ _ _
      (Scheme.zariskiTopology.pullback_stable σ ((GrothendieckTopology.mem_over_iff _ _).1 hR))
  let g' {Z : 𝒳} (m : Z ⟶ a) :
      Over.mk (((p.map m).left ≫ σ) ≫ Y₀.hom) ⟶ Y₀ :=
    Over.homMk ((p.map m).left ≫ σ) rfl
  have hmem {Z : 𝒳} (m : Z ⟶ a) : R' (p.map m) ↔ R (g' m) :=
    Sieve.overEquiv_iff R _
  let n {Z : 𝒳} (m : Z ⟶ a) : Z ⟶ baseRestrict p t (Over.mk (((p.map m).left ≫ σ) ≫ Y₀.hom)) :=
    toPull (m ≫ baseRestrictMap p t Y₀) _ (𝟙 _) (by
      rw [Functor.map_comp, Over.comp_left, map_baseRestrictMap_left, Category.id_comp]
      exact Category.assoc _ _ _)
  have hn_left {Z : 𝒳} (m : Z ⟶ a) :
      (p.map (n m)).left ≫ (pullBase p t _).left = 𝟙 _ := map_toPull_left _ _ _ _
  have hn {Z : 𝒳} (m : Z ⟶ a) : n m ≫ trans t (g' m) = m := by
    refine pull_hom_ext ?_ ((Category.assoc _ _ _).trans ((congrArg (n m ≫ ·)
      (trans_baseRestrictMap t _)).trans (toPull_baseRestrictMap _ _ _ _)))
    rw [Functor.map_comp, Over.comp_left, Category.assoc, map_trans_left, reassoc_of% hn_left]
    rfl
  have hcond {Y Z : Over (p.obj t).left} (g : Z ⟶ Y₀) (hg : R g) (k : Y ⟶ Z) :
      trans t k ≫ (s g hg : baseRestrict p t Z ⟶ x) = s (k ≫ g) (R.downward_closed hg k) :=
    ((Presieve.compatible_iff_sieveCompatible s).1 hs g k hg).symm
  have hs' {Y : Over (p.obj t).left} {g g'' : Y ⟶ Y₀} (e : g = g'') (hg : R g) :
      s g hg = s g'' (e ▸ hg) := by
    subst e; rfl
  let u : ∀ ⦃Z : 𝒳⦄ (m : Z ⟶ a), R' (p.map m) → (Z ⟶ x) :=
    fun Z m hm => n m ≫ (s (g' m) ((hmem m).1 hm) : baseRestrict p t _ ⟶ x)
  have hu : ∀ ⦃Z' Z : 𝒳⦄ (l : Z' ⟶ Z) (m : Z ⟶ a) (hm : R' (p.map m))
      (hlm : R' (p.map (l ≫ m))), u (l ≫ m) hlm = l ≫ u m hm := by
    intro Z' Z l m hm hlm
    let k : Over.mk (((p.map (l ≫ m)).left ≫ σ) ≫ Y₀.hom) ⟶
        Over.mk (((p.map m).left ≫ σ) ≫ Y₀.hom) := Over.homMk (p.map l).left (by simp)
    have hk : g' (l ≫ m) = k ≫ g' m := by
      ext
      simp [g', k]
    have hnk : n (l ≫ m) ≫ trans t k = l ≫ n m := by
      refine pull_hom_ext ?_ ?_
      · exact (map_comp_trans_left (n (l ≫ m)) k).trans
          (((congrArg (· ≫ k.left) (hn_left (l ≫ m))).trans (Category.id_comp _)).trans
            ((Category.comp_id _).symm.trans
              ((congrArg ((p.map l).left ≫ ·) (hn_left m).symm).trans
                ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
                  ((congrArg (·.left) (p.map_comp l (n m))).trans (Over.comp_left _ _ _ _ _)).symm)))))
      · simp [n]
    change n (l ≫ m) ≫ _ = l ≫ n m ≫ _
    rw [hs' hk ((hmem _).1 hlm), ← hcond (g' m) ((hmem m).1 hm) k]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnk).trans (Category.assoc _ _ _))
  obtain ⟨φ, hφ, hφu⟩ := IsStackInGroupoids.existsUnique_hom (p := p) R' (hJ _ hR')
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _ R' hR') u hu
  refine ⟨φ, fun Y g hg => ?_, fun φ' hφ' => hφu φ' fun Z m hm => ?_⟩
  · change trans t g ≫ φ = s g hg
    let k : Over.mk (((p.map (trans t g)).left ≫ σ) ≫ Y₀.hom) ⟶ Y :=
      Over.homMk (pullBase p t Y).left (by
        change _ = ((p.map (trans t g)).left ≫ σ) ≫ Y₀.hom
        rw [map_trans_left, Category.assoc, Over.w])
    have hk : g' (trans t g) = k ≫ g := Over.OverMorphism.ext (map_trans_left t g)
    have hm : R' (p.map (trans t g)) := (hmem _).2 (hk ▸ R.downward_closed hg k)
    have hnk : n (trans t g) ≫ trans t k = 𝟙 _ := by
      refine pull_hom_ext ?_ (by simp [n])
      exact (map_comp_trans_left (n (trans t g)) k).trans
        (((congrArg (· ≫ k.left) (hn_left (trans t g))).trans (Category.id_comp _)).trans
          ((Category.id_comp _).symm.trans (congrArg (· ≫ (pullBase p t Y).left)
            ((congrArg (·.left) (p.map_id _)).trans (Over.id_left _)).symm)))
    rw [hφ _ hm]
    change n _ ≫ s (g' _) _ = _
    rw [hs' hk ((hmem _).1 hm), ← hcond g hg k]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnk).trans (Category.id_comp _))
  · calc m ≫ (φ' : a ⟶ x) = n m ≫ trans t (g' m) ≫ φ' := ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (φ' : a ⟶ x)) (hn m))).symm
      _ = u m hm := congrArg (n m ≫ ·) (hφ' (g' m) ((hmem m).1 hm))

end CategoryTheory.Functor
