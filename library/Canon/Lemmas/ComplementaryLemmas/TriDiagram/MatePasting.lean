import Canon.Lemmas.ComplementaryLemmas.TriDiagram.Mate
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor

/-!
# Mates of pasted squares

How the mate of a pasted square is pasted from the mates of the two squares, when the composite
sides are given up to isomorphism (`mateEquiv_vpaste`, `mateEquiv_hpaste`); the relation of a cube
for mates (`cube_mate`); the coherence of right adjoints of composites (`conjugate_assoc`); and the
2-morphisms that a pseudofunctor from a strict bicategory attaches to pasted commutative squares
(`isoMapOfCommSq_horiz`, `isoMapOfCommSq_vert`).
-/

universe w v u w' v' u'

open CategoryTheory Bicategory

namespace ComplementaryLemmas.TriDiagram

section

variable {B : Type u} [Bicategory.{w, v} B]

section

variable {a b c d e f : B}

/-- `leftAdjointSquare.hcomp` between two further 2-morphisms. -/
theorem comp_hcomp_comp {g : a ⟶ d} {h : b ⟶ e} {k : c ⟶ f} {l₁ : a ⟶ b} {l₂ : d ⟶ e}
    {l₃ : b ⟶ c} {l₄ : e ⟶ f} {x y : a ⟶ f} (i : x ⟶ g ≫ l₂ ≫ l₄) (j : (l₁ ≫ l₃) ≫ k ⟶ y)
    (α : g ≫ l₂ ⟶ l₁ ≫ h) (β : h ≫ l₄ ⟶ l₃ ≫ k) :
    i ≫ (α_ _ _ _).inv ≫ α ▷ l₄ ≫ (α_ _ _ _).hom ≫ l₁ ◁ β ≫ (α_ _ _ _).inv ≫ j =
      i ≫ leftAdjointSquare.hcomp α β ≫ j := by
  simp only [leftAdjointSquare.hcomp, Category.assoc]

/-- `leftAdjointSquare.vcomp` between two further 2-morphisms. -/
theorem comp_vcomp_comp {g₁ : a ⟶ c} {g₂ : c ⟶ e} {h₁ : b ⟶ d} {h₂ : d ⟶ f} {l₁ : a ⟶ b}
    {l₂ : c ⟶ d} {l₃ : e ⟶ f} {x y : a ⟶ f} (i : x ⟶ (g₁ ≫ g₂) ≫ l₃) (j : l₁ ≫ h₁ ≫ h₂ ⟶ y)
    (α : g₁ ≫ l₂ ⟶ l₁ ≫ h₁) (β : g₂ ≫ l₃ ⟶ l₂ ≫ h₂) :
    i ≫ (α_ _ _ _).hom ≫ g₁ ◁ β ≫ (α_ _ _ _).inv ≫ α ▷ h₂ ≫ (α_ _ _ _).hom ≫ j =
      i ≫ leftAdjointSquare.vcomp α β ≫ j := by
  simp only [leftAdjointSquare.vcomp, Category.assoc]

end

section

variable {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
  {r₂ : f ⟶ e} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)

/-- The mate of a square followed by a 2-morphism on its right side. -/
theorem mateEquiv_comp_whiskerLeft {h' : d ⟶ f} (θ : g ≫ l₂ ⟶ l₁ ≫ h) (j : h ⟶ h') :
    mateEquiv adj₁ adj₂ (θ ≫ l₁ ◁ j) = mateEquiv adj₁ adj₂ θ ≫ j ▷ r₂ := by
  rw [mateEquiv_apply', mateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ g ◁ adj₂.unit ⊗≫ r₁ ◁ θ ▷ r₂ ⊗≫
          ((r₁ ≫ l₁) ◁ j ≫ adj₁.counit ▷ h') ▷ r₂ ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- The mate of a square followed by a 2-morphism of left adjoints. -/
theorem mateEquiv_comp_whiskerRight {l₁' : c ⟶ d} {r₁' : d ⟶ c} (adj₁' : l₁' ⊣ r₁')
    (θ : g ≫ l₂ ⟶ l₁ ≫ h) (i : l₁ ⟶ l₁') :
    mateEquiv adj₁' adj₂ (θ ≫ i ▷ h) =
      conjugateEquiv adj₁' adj₁ i ▷ g ≫ mateEquiv adj₁ adj₂ θ := by
  have key := mateEquiv_vcomp adj₁' adj₁ adj₂ ((λ_ _).hom ≫ i ≫ (ρ_ _).inv) θ
  have h₁ : mateEquiv adj₁' adj₂ (θ ≫ i ▷ h) = r₁' ◁ (λ_ g).inv ≫ mateEquiv adj₁' adj₂
      (leftAdjointSquare.vcomp ((λ_ _).hom ≫ i ≫ (ρ_ _).inv) θ) ≫ (λ_ h).hom ▷ r₂ := by
    rw [mateEquiv_apply', mateEquiv_apply', leftAdjointSquare.vcomp]
    bicategory
  rw [h₁, key, rightAdjointSquare.vcomp, conjugateEquiv_apply]
  bicategory

end

section

variable {c d e f x y : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
  {r₂ : f ⟶ e} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)

/-- The mate of two squares pasted along the sides that have no adjoint. -/
theorem mateEquiv_vpaste {g₂ : e ⟶ x} {h₂ : f ⟶ y} {l₃ : x ⟶ y} {r₃ : y ⟶ x} (adj₃ : l₃ ⊣ r₃)
    {g' : c ⟶ x} {h' : d ⟶ y} (i : g' ⟶ g ≫ g₂) (j : h ≫ h₂ ⟶ h') (α : g ≫ l₂ ⟶ l₁ ≫ h)
    (β : g₂ ≫ l₃ ⟶ l₂ ≫ h₂) :
    mateEquiv adj₁ adj₃ (i ▷ l₃ ≫ leftAdjointSquare.vcomp α β ≫ l₁ ◁ j) =
      r₁ ◁ i ≫ rightAdjointSquare.vcomp (mateEquiv adj₁ adj₂ α) (mateEquiv adj₂ adj₃ β) ≫
        j ▷ r₃ := by
  rw [mateEquiv_whiskerRight, mateEquiv_comp_whiskerLeft, mateEquiv_vcomp adj₁ adj₂ adj₃]

/-- The mate of two squares pasted along the sides that have adjoints. -/
theorem mateEquiv_hpaste {l₃ : d ⟶ x} {r₃ : x ⟶ d} {l₄ : f ⟶ y} {r₄ : y ⟶ f} {k : x ⟶ y}
    (adj₃ : l₃ ⊣ r₃) (adj₄ : l₄ ⊣ r₄) {l : c ⟶ x} {r : x ⟶ c} {l' : e ⟶ y} {r' : y ⟶ e}
    (adj : l ⊣ r) (adj' : l' ⊣ r') (i : l' ⟶ l₂ ≫ l₄) (j : l₁ ≫ l₃ ⟶ l) (α : g ≫ l₂ ⟶ l₁ ≫ h)
    (β : h ≫ l₄ ⟶ l₃ ≫ k) :
    mateEquiv adj adj' (g ◁ i ≫ leftAdjointSquare.hcomp α β ≫ j ▷ k) =
      conjugateEquiv adj (adj₁.comp adj₃) j ▷ g ≫
        rightAdjointSquare.hcomp (mateEquiv adj₁ adj₂ α) (mateEquiv adj₃ adj₄ β) ≫
        k ◁ conjugateEquiv (adj₂.comp adj₄) adj' i := by
  rw [← Category.assoc, mateEquiv_comp_whiskerRight (adj₁.comp adj₃),
    mateEquiv_whiskerLeft _ (adj₂.comp adj₄), mateEquiv_hcomp]

/-- The mate of an identity square whose sides without adjoint are identities. -/
theorem mateEquiv_vid {g : c ⟶ c} {h : d ⟶ d} (i : g ⟶ 𝟙 c) (j : 𝟙 d ⟶ h) :
    mateEquiv adj₁ adj₁ (i ▷ l₁ ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫ l₁ ◁ j) =
      r₁ ◁ i ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫ j ▷ r₁ := by
  rw [mateEquiv_whiskerRight, ← Category.assoc (λ_ _).hom, mateEquiv_comp_whiskerLeft,
    mateEquiv_leftUnitor_hom_rightUnitor_inv, Category.assoc]

/-- The mate of an identity square whose sides with adjoints are identities. -/
theorem mateEquiv_hid {l : c ⟶ c} {r : c ⟶ c} {l' : e ⟶ e} {r' : e ⟶ e} (adj : l ⊣ r)
    (adj' : l' ⊣ r') (i : l' ⟶ 𝟙 e) (j : 𝟙 c ⟶ l) :
    mateEquiv adj adj' (g ◁ i ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫ j ▷ g) =
      conjugateEquiv adj (.id c) j ▷ g ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫
        g ◁ conjugateEquiv (.id e) adj' i := by
  have h₀ : mateEquiv (.id c) (.id e) ((ρ_ g).hom ≫ (λ_ g).inv) = (λ_ g).hom ≫ (ρ_ g).inv := by
    rw [mateEquiv_apply']
    dsimp [Adjunction.id]
    bicategory
  rw [mateEquiv_whiskerLeft _ (.id e), ← Category.assoc (ρ_ _).hom,
    mateEquiv_comp_whiskerRight (.id c), h₀]
  simp only [Category.assoc]

end

section

variable {a b c d a' b' c' d' : B} {n₀ : a ⟶ b} {m₀ : b ⟶ d} {m₁ : a ⟶ c} {n₁ : c ⟶ d}
  {n₀' : a' ⟶ b'} {m₀' : b' ⟶ d'} {m₁' : a' ⟶ c'} {n₁' : c' ⟶ d'} {la : a ⟶ a'} {lb : b ⟶ b'}
  {lc : c ⟶ c'} {ld : d ⟶ d'} {μ : n₀ ≫ m₀ ⟶ m₁ ≫ n₁} {μ' : n₀' ≫ m₀' ⟶ m₁' ≫ n₁'}
  {σ₀ : n₀ ≫ lb ⟶ la ≫ n₀'} {σ₁ : n₁ ≫ ld ⟶ lc ≫ n₁'} {ρ₀ : m₀ ≫ ld ⟶ lb ≫ m₀'}
  {ρ₁ : m₁ ≫ lc ⟶ la ≫ m₁'}

/-- The relation of a cube, two faces of which paste to the same square in two ways. -/
theorem cube_of_pasting {v : b ⟶ d'} {v' : a ⟶ c'} (i : v ≅ m₀ ≫ ld) (i' : v' ≅ m₁ ≫ lc)
    (j : v ≅ lb ≫ m₀') (j' : v' ≅ la ≫ m₁') (hρ₀ : ρ₀ = i.inv ≫ j.hom) (hρ₁ : ρ₁ = i'.inv ≫ j'.hom)
    (h : n₀ ◁ i.hom ≫ leftAdjointSquare.hcomp μ σ₁ ≫ i'.inv ▷ n₁' =
      n₀ ◁ j.hom ≫ leftAdjointSquare.hcomp σ₀ μ' ≫ j'.inv ▷ n₁') :
    μ ▷ ld ≫ leftAdjointSquare.vcomp ρ₁ σ₁ = leftAdjointSquare.vcomp σ₀ ρ₀ ≫ la ◁ μ' := by
  have h' : leftAdjointSquare.hcomp μ σ₁ ≫ ρ₁ ▷ n₁' =
      n₀ ◁ ρ₀ ≫ leftAdjointSquare.hcomp σ₀ μ' := by
    rw [← cancel_epi (n₀ ◁ i.hom), hρ₀, hρ₁, comp_whiskerRight, ← Category.assoc _ (i'.inv ▷ n₁'),
      ← Category.assoc, h]
    simp
  rw [leftAdjointSquare.hcomp, leftAdjointSquare.hcomp] at h'
  rw [leftAdjointSquare.vcomp, leftAdjointSquare.vcomp, ← cancel_epi (α_ _ _ _).inv,
    ← cancel_mono (α_ _ _ _).inv]
  simpa using h'

/-- The relation of a cube for the mates of four of its faces. -/
theorem cube_mate {ra : a' ⟶ a} {rb : b' ⟶ b} {rc : c' ⟶ c} {rd : d' ⟶ d} (adja : la ⊣ ra)
    (adjb : lb ⊣ rb) (adjc : lc ⊣ rc) (adjd : ld ⊣ rd)
    (h : μ ▷ ld ≫ leftAdjointSquare.vcomp ρ₁ σ₁ = leftAdjointSquare.vcomp σ₀ ρ₀ ≫ la ◁ μ') :
    ra ◁ μ ≫ rightAdjointSquare.vcomp (mateEquiv adja adjc ρ₁) (mateEquiv adjc adjd σ₁) =
      rightAdjointSquare.vcomp (mateEquiv adja adjb σ₀) (mateEquiv adjb adjd ρ₀) ≫ μ' ▷ rd := by
  rw [← mateEquiv_vcomp, ← mateEquiv_vcomp, ← mateEquiv_whiskerRight, h, mateEquiv_comp_whiskerLeft]

end

section

variable {a b c d : B} {f : a ⟶ b} {f' : b ⟶ a} (adjf : f ⊣ f')

/-- Right adjoints of composites are coherently associative. -/
theorem conjugate_assoc {g : b ⟶ c} {h : c ⟶ d} {gh : b ⟶ d} {fg : a ⟶ c} {k : a ⟶ d} {g' : c ⟶ b}
    {h' : d ⟶ c} {gh' : d ⟶ b} {fg' : c ⟶ a} {k' : d ⟶ a} (adjg : g ⊣ g') (adjh : h ⊣ h')
    (adjfg : fg ⊣ fg') (adjgh : gh ⊣ gh') (adjk : k ⊣ k') (i : f ≫ g ⟶ fg) (j : g ≫ h ⟶ gh)
    (p : fg ≫ h ⟶ k) (q : f ≫ gh ⟶ k) (e : i ▷ h ≫ p = (α_ f g h).hom ≫ f ◁ j ≫ q) :
    conjugateEquiv adjk (adjfg.comp adjh) p ≫ h' ◁ conjugateEquiv adjfg (adjf.comp adjg) i =
      conjugateEquiv adjk (adjf.comp adjgh) q ≫ conjugateEquiv adjgh (adjg.comp adjh) j ▷ f' ≫
        (α_ h' g' f').hom := by
  rw [← Bicategory.conjugateEquiv_whiskerRight, ← Bicategory.conjugateEquiv_whiskerLeft,
    Bicategory.conjugateEquiv_comp, e, ← Bicategory.conjugateEquiv_associator_hom adjf adjg adjh,
    Bicategory.conjugateEquiv_comp, Bicategory.conjugateEquiv_comp, Category.assoc]

/-- The right adjoint of a composite with an identity on the right. -/
theorem conjugate_comp_id {u u' : b ⟶ b} (adju : u ⊣ u') (i : 𝟙 b ⟶ u) (p : f ≫ u ⟶ f)
    (e : f ◁ i ≫ p = (ρ_ f).hom) :
    conjugateEquiv adjf (adjf.comp adju) p ≫ conjugateEquiv adju (.id b) i ▷ f' =
      (λ_ f').inv := by
  rw [← Bicategory.conjugateEquiv_whiskerLeft, Bicategory.conjugateEquiv_comp, e,
    ← Category.comp_id (ρ_ f).hom, conjugateEquiv_comp_id_right_apply,
    Bicategory.conjugateEquiv_id, Category.id_comp]

/-- The right adjoint of a composite with an identity on the left. -/
theorem conjugate_id_comp {u u' : a ⟶ a} (adju : u ⊣ u') (i : 𝟙 a ⟶ u) (p : u ≫ f ⟶ f)
    (e : i ▷ f ≫ p = (λ_ f).hom) :
    conjugateEquiv adjf (adju.comp adjf) p ≫ f' ◁ conjugateEquiv adju (.id a) i =
      (ρ_ f').inv := by
  rw [← Bicategory.conjugateEquiv_whiskerRight, Bicategory.conjugateEquiv_comp, e,
    ← Category.comp_id (λ_ f).hom, conjugateEquiv_id_comp_right_apply,
    Bicategory.conjugateEquiv_id, Category.id_comp]

end

end

section

variable {B : Type u} [Bicategory.{w, v} B] [Strict B] {D : Type u'} [Bicategory.{w', v'} D]
  (F : B ⥤ᵖ D)

/-- The 2-morphism of two commutative squares pasted horizontally. -/
theorem isoMapOfCommSq_horiz {X₁ X₂ X₃ Y₁ Y₂ Y₃ : B} {t : X₁ ⟶ X₂} {t' : X₂ ⟶ X₃} {l : X₁ ⟶ Y₁}
    {m : X₂ ⟶ Y₂} {r : X₃ ⟶ Y₃} {b : Y₁ ⟶ Y₂} {b' : Y₂ ⟶ Y₃} {t'' : X₁ ⟶ X₃} {b'' : Y₁ ⟶ Y₃}
    (s : CommSq t l m b) (s' : CommSq t' m r b') (s'' : CommSq t'' l r b'') (ht : t ≫ t' = t'')
    (hb : b ≫ b' = b'') :
    (F.isoMapOfCommSq s'').hom =
      (F.mapComp' t t' t'' ht).hom ▷ F.map r ≫
        leftAdjointSquare.vcomp (F.isoMapOfCommSq s).hom (F.isoMapOfCommSq s').hom ≫
          F.map l ◁ (F.mapComp' b b' b'' hb).inv := by
  have h₁ := F.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom t t' r t'' (t' ≫ r) (t'' ≫ r) ht rfl
    (by rw [← ht])
  have h₂ := F.mapComp'₀₁₃_inv_comp_mapComp'₀₂₃_hom t m b' (t ≫ m) (t' ≫ r) (t'' ≫ r) rfl
    s'.w.symm (by rw [← ht, Category.assoc])
  have h₃ := F.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom l b b' (t ≫ m) b'' (t'' ≫ r) s.w.symm hb
    (by rw [← ht, Category.assoc, ← s'.w, Category.assoc])
  rw [F.isoMapOfCommSq_eq s'' _ rfl, F.isoMapOfCommSq_eq s' _ rfl, F.isoMapOfCommSq_eq s _ rfl,
    ← comp_vcomp_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← reassoc_of% h₁, ← reassoc_of% h₂, Iso.hom_inv_id_assoc, ← h₃, Iso.hom_inv_id_assoc]

/-- The 2-morphism of two commutative squares pasted vertically. -/
theorem isoMapOfCommSq_vert {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : B} {t : X₁ ⟶ X₂} {l : X₁ ⟶ Y₁} {r : X₂ ⟶ Y₂}
    {m : Y₁ ⟶ Y₂} {l' : Y₁ ⟶ Z₁} {r' : Y₂ ⟶ Z₂} {b : Z₁ ⟶ Z₂} {l'' : X₁ ⟶ Z₁} {r'' : X₂ ⟶ Z₂}
    (s : CommSq t l r m) (s' : CommSq m l' r' b) (s'' : CommSq t l'' r'' b) (hl : l ≫ l' = l'')
    (hr : r ≫ r' = r'') :
    (F.isoMapOfCommSq s'').hom =
      F.map t ◁ (F.mapComp' r r' r'' hr).hom ≫
        leftAdjointSquare.hcomp (F.isoMapOfCommSq s).hom (F.isoMapOfCommSq s').hom ≫
          (F.mapComp' l l' l'' hl).inv ▷ F.map b := by
  have e : t ≫ r'' = l ≫ m ≫ r' := by rw [← hr, ← Category.assoc, s.w, Category.assoc]
  have h₁ := F.mapComp'₀₁₃_inv_comp_mapComp'₀₂₃_hom t r r' (t ≫ r) r'' (t ≫ r'') rfl hr rfl
  have h₂ := F.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom l m r' (t ≫ r) (m ≫ r') (t ≫ r'') s.w.symm rfl
    (by rw [e, s.w, Category.assoc])
  have h₃ := F.mapComp'₀₁₃_inv_comp_mapComp'₀₂₃_hom l l' b l'' (m ≫ r') (t ≫ r'') hl s'.w.symm
    e.symm
  rw [F.isoMapOfCommSq_eq s'' _ rfl, F.isoMapOfCommSq_eq s' _ rfl, F.isoMapOfCommSq_eq s _ rfl,
    ← comp_hcomp_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← reassoc_of% h₁, ← reassoc_of% h₂, Iso.hom_inv_id_assoc, ← h₃, Iso.hom_inv_id_assoc]

/-- The 2-morphism of a commutative square whose horizontal maps are identities. -/
theorem isoMapOfCommSq_id_horiz {X Y : B} {t : X ⟶ X} {f : X ⟶ Y} {b : Y ⟶ Y}
    (s : CommSq t f f b) (ht : t = 𝟙 X) (hb : b = 𝟙 Y) :
    (F.isoMapOfCommSq s).hom =
      (F.mapId' t ht).hom ▷ F.map f ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫ F.map f ◁ (F.mapId' b hb).inv := by
  subst ht hb
  simp [F.isoMapOfCommSq_horiz_id, Pseudofunctor.mapId'_eq_mapId]

/-- The 2-morphism of a commutative square whose vertical maps are identities. -/
theorem isoMapOfCommSq_id_vert {X Y : B} {t : X ⟶ Y} {l : X ⟶ X} {r : Y ⟶ Y}
    (s : CommSq t l r t) (hl : l = 𝟙 X) (hr : r = 𝟙 Y) :
    (F.isoMapOfCommSq s).hom =
      F.map t ◁ (F.mapId' r hr).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫ (F.mapId' l hl).inv ▷ F.map t := by
  subst hl hr
  simp [F.isoMapOfCommSq_vert_id, Pseudofunctor.mapId'_eq_mapId]

/-- A pseudofunctor and a composite with an identity on the right. -/
theorem mapComp'_comp_id {X Y : B} {f : X ⟶ Y} {u : Y ⟶ Y} (hu : u = 𝟙 Y) (h : f ≫ u = f) :
    F.map f ◁ (F.mapId' u hu).inv ≫ (F.mapComp' f u f h).inv = (ρ_ _).hom := by
  subst hu
  simp [F.mapComp'_comp_id_inv, Pseudofunctor.mapId'_eq_mapId]

/-- A pseudofunctor and a composite with an identity on the left. -/
theorem mapComp'_id_comp {X Y : B} {f : X ⟶ Y} {u : X ⟶ X} (hu : u = 𝟙 X) (h : u ≫ f = f) :
    (F.mapId' u hu).inv ▷ F.map f ≫ (F.mapComp' u f f h).inv = (λ_ _).hom := by
  subst hu
  simp [F.mapComp'_id_comp_inv, Pseudofunctor.mapId'_eq_mapId]

end

end ComplementaryLemmas.TriDiagram
