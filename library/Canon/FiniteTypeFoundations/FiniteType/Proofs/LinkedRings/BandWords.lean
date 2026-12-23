/-
Morphisms of products of bands which are given by words of crossings.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.BandTransport

/-!
# Words of crossings between tagged products of bands

An object is seen as a product of bands, each band with a number as its tag.  A morphism carries
one such product to another when some word of crossings gives it and takes the tags to the tags.
Such morphisms contain the structural isomorphisms and the braidings, and are closed under
composition and both whiskerings, so that composites of these are words of crossings which move
the tagged bands as the tags say.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.Bands`, `Carries`.

## Main results

* `FiniteTypeFoundations.LinkedRings.Carries.exists_word`: the word, with all letters in range.
* `FiniteTypeFoundations.LinkedRings.toPerm_eq_of_tags`: the braid of a word follows a tag which
  occurs once.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object as a product of tagged bands. -/
structure Bands (X : C) where
  /-- The bands. -/
  objs : List C
  /-- Their tags. -/
  tags : List ℕ
  length_tags : tags.length = objs.length
  /-- The object is their product. -/
  iso : prodList objs ≅ X

variable {X Y Z : C}

/-- No band. -/
def Bands.nil : Bands (𝟙_ C) :=
  ⟨[], [], rfl, Iso.refl (𝟙_ C)⟩

/-- One band. -/
def Bands.single (a : C) (t : ℕ) : Bands a :=
  ⟨[a], [t], rfl, ρ_ a⟩

/-- The bands of two objects side by side. -/
def Bands.tensor (b : Bands X) (b' : Bands Y) : Bands (X ⊗ Y) :=
  ⟨b.objs ++ b'.objs, b.tags ++ b'.tags,
    by simp only [List.length_append, b.length_tags, b'.length_tags],
    (appendIso b.objs b'.objs).symm ≪≫ tensorIso b.iso b'.iso⟩

/-- A list of bands, all with one tag. -/
def Bands.ofList (L : List C) (t : ℕ) : Bands (prodList L) :=
  ⟨L, List.replicate L.length t, List.length_replicate, Iso.refl _⟩

/-- No bands after others. -/
theorem appendIso_nil : ∀ L : List C,
    (appendIso L []).hom ≫ eqToHom (congrArg prodList (List.append_nil L)) = (ρ_ (prodList L)).hom
  | [] => by
    show (λ_ (𝟙_ C)).hom ≫ 𝟙 _ = (ρ_ (𝟙_ C)).hom
    rw [Category.comp_id, unitors_equal]
  | a :: L => by
    have h := appendIso_nil L
    have e : ∀ {M M' : List C} (q : M = M') (q' : a :: M = a :: M'),
        eqToHom (congrArg prodList q') = a ◁ eqToHom (congrArg prodList q) := by
      rintro M _ rfl q'
      exact (MonoidalCategory.whiskerLeft_id a _).symm
    refine (congrArg ((appendIso (a :: L) []).hom ≫ ·)
      (e (List.append_nil L) (List.append_nil (a :: L)))).trans ?_
    show ((α_ a (prodList L) (𝟙_ C)).hom ≫ a ◁ (appendIso L []).hom) ≫
      a ◁ eqToHom (congrArg prodList (List.append_nil L)) = (ρ_ (a ⊗ prodList L)).hom
    have g : ∀ {Q : C} (x : prodList L ⊗ 𝟙_ C ⟶ Q) (y : Q ⟶ prodList L),
        x ≫ y = (ρ_ (prodList L)).hom →
          ((α_ a (prodList L) (𝟙_ C)).hom ≫ a ◁ x) ≫ a ◁ y = (ρ_ (a ⊗ prodList L)).hom := by
      intro Q x y hxy
      rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hxy]
      exact (rightUnitor_tensor_hom _ _).symm
    exact g _ _ h

/-- Three lists of bands. -/
theorem appendIso_assoc : ∀ L M N : List C,
    (appendIso L M).hom ▷ prodList N ≫ (appendIso (L ++ M) N).hom ≫
        eqToHom (congrArg prodList (List.append_assoc L M N)) =
      (α_ (prodList L) (prodList M) (prodList N)).hom ≫ prodList L ◁ (appendIso M N).hom ≫
        (appendIso L (M ++ N)).hom
  | [], M, N => by
    show (λ_ (prodList M)).hom ▷ prodList N ≫ (appendIso M N).hom ≫ 𝟙 _ =
      (α_ (𝟙_ C) (prodList M) (prodList N)).hom ≫ 𝟙_ C ◁ (appendIso M N).hom ≫
        (λ_ (prodList (M ++ N))).hom
    monoidal
  | a :: L, M, N => by
    have h := appendIso_assoc L M N
    have e : ∀ {P P' : List C} (q : P = P') (q' : a :: P = a :: P'),
        eqToHom (congrArg prodList q') = a ◁ eqToHom (congrArg prodList q) := by
      rintro P _ rfl q'
      exact (MonoidalCategory.whiskerLeft_id a _).symm
    refine (congrArg (fun t => (appendIso (a :: L) M).hom ▷ prodList N ≫
      (appendIso (a :: (L ++ M)) N).hom ≫ t)
      (e (List.append_assoc L M N) (List.append_assoc (a :: L) M N))).trans ?_
    show ((α_ a (prodList L) (prodList M)).hom ≫ a ◁ (appendIso L M).hom) ▷ prodList N ≫
      ((α_ a (prodList (L ++ M)) (prodList N)).hom ≫ a ◁ (appendIso (L ++ M) N).hom) ≫
        a ◁ eqToHom (congrArg prodList (List.append_assoc L M N)) =
      (α_ (a ⊗ prodList L) (prodList M) (prodList N)).hom ≫
        (a ⊗ prodList L) ◁ (appendIso M N).hom ≫
          ((α_ a (prodList L) (prodList (M ++ N))).hom ≫ a ◁ (appendIso L (M ++ N)).hom)
    calc _ = 𝟙 _ ⊗≫ a ◁ ((appendIso L M).hom ▷ prodList N ≫ (appendIso (L ++ M) N).hom ≫
          eqToHom (congrArg prodList (List.append_assoc L M N))) := by monoidal
      _ = _ := by rw [h]; monoidal

/-- A word within a list leaves what follows alone. -/
private theorem permuteBy_append_right {β : Type*} : ∀ (w : List (ℕ × Bool)) (L R : List β),
    (∀ c ∈ w, c.1 + 1 < L.length) → permuteBy w (L ++ R) = permuteBy w L ++ R
  | [], _, _, _ => rfl
  | c :: w, L, R, h => by
    have hs : ∀ (i : ℕ) (L : List β), i + 1 < L.length → swapAt i (L ++ R) = swapAt i L ++ R := by
      intro i
      induction i with
      | zero => intro L hL; match L, hL with | _ :: _ :: _, _ => rfl
      | succ i ih =>
        intro L hL
        match L, hL with
        | a :: L, hL => exact congrArg (a :: ·) (ih L (by simpa using hL))
    show permuteBy w (swapAt c.1 (L ++ R)) = permuteBy w (swapAt c.1 L) ++ R
    rw [hs _ _ (h c List.mem_cons_self), permuteBy_append_right w _ R fun d hd => by
      rw [length_swapAt]; exact h d (List.mem_cons_of_mem _ hd)]

variable [BraidedCategory C]

/-- A word of crossings gives the morphism and takes the tags to the tags. -/
def Carries (b : Bands X) (b' : Bands Y) (f : X ⟶ Y) : Prop :=
  ∃ w, permuteBy w b.tags = b'.tags ∧
    crossTo w b.objs = ⟨b'.objs, b.iso.hom ≫ f ≫ b'.iso.inv⟩

namespace Carries

/-- An identification of the same bands. -/
theorem of_eq {b : Bands X} {b' : Bands Y} {f : X ⟶ Y} (ho : b.objs = b'.objs)
    (ht : b.tags = b'.tags)
    (hf : b.iso.hom ≫ f = eqToHom (congrArg prodList ho) ≫ b'.iso.hom) : Carries b b' f := by
  obtain ⟨L, T, hT, e⟩ := b
  obtain ⟨L', T', hT', e'⟩ := b'
  dsimp only at ho ht hf
  subst ho ht
  refine ⟨[], rfl, Sigma.ext rfl (heq_of_eq ?_)⟩
  show 𝟙 _ = e.hom ≫ f ≫ e'.inv
  rw [← Category.assoc, hf]
  simp

theorem congr {b : Bands X} {b' : Bands Y} {f g : X ⟶ Y} (h : Carries b b' f) (e : f = g) :
    Carries b b' g :=
  e ▸ h

theorem comp {b : Bands X} {b' : Bands Y} {b'' : Bands Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : Carries b b' f) (h' : Carries b' b'' g) : Carries b b'' (f ≫ g) := by
  obtain ⟨w, ht, hw⟩ := h
  obtain ⟨w', ht', hw'⟩ := h'
  refine ⟨w ++ w', by rw [permuteBy_append, ht, ht'], ?_⟩
  rw [crossTo_append]
  show afterTo (crossTo w b.objs).2 (crossTo w' (crossTo w b.objs).1) = _
  rw [hw]
  show afterTo _ (crossTo w' b'.objs) = _
  rw [hw']
  exact Sigma.ext rfl (heq_of_eq (by simp [afterTo]))

/-- The inverse is carried back. -/
theorem inv {b : Bands X} {b' : Bands Y} {e : X ≅ Y} (h : Carries b b' e.hom) :
    Carries b' b e.inv := by
  obtain ⟨w, ht, hw⟩ := h
  refine ⟨w.reverse.map fun c => (c.1, !c.2), ?_, ?_⟩
  · have h₁ := permuteBy_undo (w.reverse.map fun c => (c.1, !c.2)) b.tags
    simp only [List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def,
      Bool.not_not, Prod.mk.eta, List.map_id'] at h₁
    rw [ht] at h₁
    simpa [List.map_reverse] using h₁
  · refine (crossTo_undo_of (b.iso ≪≫ e ≪≫ b'.iso.symm) hw).trans (Sigma.ext rfl (heq_of_eq ?_))
    simp

theorem whiskerLeft {A : C} (a : Bands A) {b : Bands X} {b' : Bands Y} {f : X ⟶ Y}
    (h : Carries b b' f) : Carries (a.tensor b) (a.tensor b') (A ◁ f) := by
  obtain ⟨w, ht, hw⟩ := h
  refine ⟨shiftBy a.objs.length w, ?_, ?_⟩
  · show permuteBy _ (a.tags ++ b.tags) = a.tags ++ b'.tags
    rw [← a.length_tags, permuteBy_shiftBy, ht]
  · refine ((crossTo_shiftBy a.objs w b.objs).trans (congrArg (preTo a.objs) hw)).trans
      (Sigma.ext rfl (heq_of_eq ?_))
    show (appendIso a.objs b.objs).inv ≫ prodList a.objs ◁ (b.iso.hom ≫ f ≫ b'.iso.inv) ≫
        (appendIso a.objs b'.objs).hom =
      ((appendIso a.objs b.objs).inv ≫ (a.iso.hom ⊗ₘ b.iso.hom)) ≫ A ◁ f ≫
        ((a.iso.inv ⊗ₘ b'.iso.inv) ≫ (appendIso a.objs b'.objs).hom)
    simp [← id_tensorHom, tensorHom_comp_tensorHom_assoc]

theorem whiskerRight {A : C} {b : Bands X} {b' : Bands Y} {f : X ⟶ Y} (h : Carries b b' f)
    (a : Bands A) : Carries (b.tensor a) (b'.tensor a) (f ▷ A) := by
  obtain ⟨w, ht, hw⟩ := h
  obtain ⟨u, hu⟩ : ∃ u, u = positions (braidWordOf b.objs.length w) := ⟨_, rfl⟩
  have hlt : ∀ c ∈ u, c.1 + 1 < b.objs.length := fun c hc => by
    subst hu
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hc
    have := d.1.isLt
    omega
  refine ⟨u, ?_, ?_⟩
  · show permuteBy u (b.tags ++ a.tags) = b'.tags ++ a.tags
    rw [permuteBy_append_right u _ _ (by rwa [b.length_tags]), hu,
      permuteBy_braidWordOf w b.length_tags, ht]
  · refine (crossTo_appendTo a.objs u b.objs hlt).trans ?_
    rw [hu, crossTo_positions_braidWordOf w b.objs rfl, hw]
    refine Sigma.ext rfl (heq_of_eq ?_)
    show (appendIso b.objs a.objs).inv ≫ (b.iso.hom ≫ f ≫ b'.iso.inv) ▷ prodList a.objs ≫
        (appendIso b'.objs a.objs).hom =
      ((appendIso b.objs a.objs).inv ≫ (b.iso.hom ⊗ₘ a.iso.hom)) ≫ f ▷ A ≫
        ((b'.iso.inv ⊗ₘ a.iso.inv) ≫ (appendIso b'.objs a.objs).hom)
    simp [← tensorHom_id, tensorHom_comp_tensorHom_assoc]

theorem associator {A B D : C} (a : Bands A) (b : Bands B) (d : Bands D) :
    Carries ((a.tensor b).tensor d) (a.tensor (b.tensor d)) (α_ A B D).hom := by
  refine of_eq (List.append_assoc _ _ _) (List.append_assoc _ _ _) ?_
  obtain ⟨L, _, _, i⟩ := a
  obtain ⟨M, _, _, j⟩ := b
  obtain ⟨N, _, _, k⟩ := d
  show ((appendIso (L ++ M) N).inv ≫
      (((appendIso L M).inv ≫ (i.hom ⊗ₘ j.hom)) ⊗ₘ k.hom)) ≫ (α_ A B D).hom =
    eqToHom (congrArg prodList (List.append_assoc L M N)) ≫ ((appendIso L (M ++ N)).inv ≫
      (i.hom ⊗ₘ ((appendIso M N).inv ≫ (j.hom ⊗ₘ k.hom))))
  rw [← cancel_epi ((appendIso L M).hom ▷ prodList N ≫ (appendIso (L ++ M) N).hom)]
  conv_rhs => rw [Category.assoc, ← Category.assoc (appendIso (L ++ M) N).hom,
    ← Category.assoc ((appendIso L M).hom ▷ prodList N), appendIso_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← tensorHom_id, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Category.id_comp]
  exact associator_naturality _ _ _

theorem rightUnitor (b : Bands X) : Carries (b.tensor Bands.nil) b (ρ_ X).hom := by
  refine of_eq (List.append_nil _) (List.append_nil _) ?_
  obtain ⟨L, _, _, i⟩ := b
  show ((appendIso L []).inv ≫ (i.hom ⊗ₘ 𝟙 (𝟙_ C))) ≫ (ρ_ X).hom =
    eqToHom (congrArg prodList (List.append_nil L)) ≫ i.hom
  rw [← cancel_epi (appendIso L []).hom, ← Category.assoc _ (eqToHom _), appendIso_nil]
  show (appendIso L []).hom ≫ ((appendIso L []).inv ≫ (i.hom ⊗ₘ 𝟙 (𝟙_ C))) ≫ (ρ_ X).hom = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact (congrArg (· ≫ _) (tensorHom_id _ _)).trans (rightUnitor_naturality _)

omit [BraidedCategory C] in
private theorem cross_aux {P Q R R' S S' : C} (i : P ≅ X) (j : Q ≅ Y) (c : X ⊗ Y ⟶ Y ⊗ X)
    (kP : P ⊗ 𝟙_ C ≅ R') (kQ : Q ⊗ 𝟙_ C ≅ R) (u : S ⟶ P ⊗ R) (v : Q ⊗ R' ⟶ S') :
    u ≫ P ◁ kQ.inv ≫ (α_ _ _ _).inv ≫ ((i.hom ⊗ₘ j.hom) ≫ c ≫ (j.inv ⊗ₘ i.inv)) ▷ 𝟙_ C ≫
        (α_ _ _ _).hom ≫ Q ◁ kP.hom ≫ v =
      (u ≫ (i.hom ⊗ₘ (kQ.inv ≫ (j.hom ⊗ₘ 𝟙 (𝟙_ C))))) ≫
        ((α_ X Y (𝟙_ C)).inv ≫ c ▷ 𝟙_ C ≫ (α_ Y X (𝟙_ C)).hom) ≫
          ((j.inv ⊗ₘ ((i.inv ⊗ₘ 𝟙 (𝟙_ C)) ≫ kP.hom)) ≫ v) := by
  have h₁ : (i.hom ⊗ₘ (kQ.inv ≫ (j.hom ⊗ₘ 𝟙 (𝟙_ C)))) ≫ (α_ X Y (𝟙_ C)).inv =
      P ◁ kQ.inv ≫ (α_ _ _ _).inv ≫ (i.hom ⊗ₘ j.hom) ▷ 𝟙_ C := by
    rw [← tensorHom_id, ← associator_inv_naturality, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.id_comp]
  have h₂ : (α_ Y X (𝟙_ C)).hom ≫ (j.inv ⊗ₘ ((i.inv ⊗ₘ 𝟙 (𝟙_ C)) ≫ kP.hom)) =
      (j.inv ⊗ₘ i.inv) ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ Q ◁ kP.hom := by
    rw [← tensorHom_id, associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id]
  simp only [Category.assoc, comp_whiskerRight]
  rw [reassoc_of% h₁, reassoc_of% h₂]

/-- A crossing of two objects before the unit. -/
private theorem cross_nil (p : Bool) (a : Bands X) (b : Bands Y) :
    Carries (a.tensor (b.tensor Bands.nil)) (b.tensor (a.tensor Bands.nil))
      ((α_ X Y (𝟙_ C)).inv ≫ crossPair p X Y ▷ 𝟙_ C ≫ (α_ Y X (𝟙_ C)).hom) := by
  obtain ⟨L, T, hT, i⟩ := a
  obtain ⟨M, U, hU, j⟩ := b
  refine ⟨blockWord p L.length M.length, ?_, ?_⟩
  · show permuteBy _ (T ++ (U ++ [])) = U ++ (T ++ [])
    rw [← hT, ← hU]
    exact permuteBy_blockWord p T U []
  · refine (crossTo_blockWord p L M []).trans (Sigma.ext rfl (heq_of_eq ?_))
    show (appendIso L (M ++ [])).inv ≫ prodList L ◁ (appendIso M []).inv ≫
        (α_ _ _ _).inv ≫ crossPair p (prodList L) (prodList M) ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫
          prodList M ◁ (appendIso L []).hom ≫ (appendIso M (L ++ [])).hom =
      ((appendIso L (M ++ [])).inv ≫
          (i.hom ⊗ₘ ((appendIso M []).inv ≫ (j.hom ⊗ₘ 𝟙 (𝟙_ C))))) ≫
        ((α_ X Y (𝟙_ C)).inv ≫ crossPair p X Y ▷ 𝟙_ C ≫ (α_ Y X (𝟙_ C)).hom) ≫
        ((j.inv ⊗ₘ ((i.inv ⊗ₘ 𝟙 (𝟙_ C)) ≫ (appendIso L []).hom)) ≫
          (appendIso M (L ++ [])).hom)
    have hx : crossPair p (prodList L) (prodList M) =
        (i.hom ⊗ₘ j.hom) ≫ crossPair p X Y ≫ (j.inv ⊗ₘ i.inv) := by
      cases p
      · simp only [crossPair, Bool.false_eq_true, if_false]
        rw [← Category.assoc, BraidedCategory.braiding_inv_naturality]
        simp
      · simp only [crossPair, if_true]
        rw [← Category.assoc, BraidedCategory.braiding_naturality]
        simp
    rw [hx]
    exact cross_aux i j (crossPair p X Y) (appendIso L []) (appendIso M [])
      (appendIso L (M ++ [])).inv (appendIso M (L ++ [])).hom

/-- A crossing of two objects. -/
theorem crossPair (p : Bool) (a : Bands X) (b : Bands Y) :
    Carries (a.tensor b) (b.tensor a) (LinkedRings.crossPair p X Y) := by
  have hb : ∀ {U V : C} (u : Bands U) (v : Bands V),
      Carries (u.tensor v) (u.tensor (v.tensor Bands.nil)) (U ◁ (ρ_ V).inv) :=
    fun u v => ((rightUnitor v).inv).whiskerLeft u
  have h := ((hb a b).comp (cross_nil p a b)).comp ((rightUnitor a).whiskerLeft b)
  convert h using 1
  monoidal

/-- Two morphisms side by side. -/
theorem tensor {U V : C} {a : Bands X} {a' : Bands Y} {f : X ⟶ Y} (h : Carries a a' f)
    {b : Bands U} {b' : Bands V} {g : U ⟶ V} (h' : Carries b b' g) :
    Carries (a.tensor b) (a'.tensor b') (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def]
  exact (h.whiskerRight b).comp (h'.whiskerLeft a')

/-- The middle two of four exchanged. -/
theorem tensorμ {X₁ X₂ Y₁ Y₂ : C} (a : Bands X₁) (b : Bands X₂) (a' : Bands Y₁) (b' : Bands Y₂) :
    Carries ((a.tensor b).tensor (a'.tensor b')) ((a.tensor a').tensor (b.tensor b'))
      (MonoidalCategory.tensorμ X₁ X₂ Y₁ Y₂) :=
  ((associator a b _).comp ((associator b a' b').inv.whiskerLeft a)).comp
    (((((crossPair true b a').whiskerRight b').whiskerLeft a).comp
      ((associator a' b b').whiskerLeft a)).comp (associator a a' _).inv) |>.congr (by
        simp [MonoidalCategory.tensorμ, LinkedRings.crossPair])

/-- The middle two of four exchanged back. -/
theorem tensorδ {X₁ X₂ Y₁ Y₂ : C} (a : Bands X₁) (b : Bands X₂) (a' : Bands Y₁) (b' : Bands Y₂) :
    Carries ((a.tensor a').tensor (b.tensor b')) ((a.tensor b).tensor (a'.tensor b'))
      (MonoidalCategory.tensorδ X₁ X₂ Y₁ Y₂) :=
  inv (e := { hom := MonoidalCategory.tensorμ X₁ X₂ Y₁ Y₂,
              inv := MonoidalCategory.tensorδ X₁ X₂ Y₁ Y₂ }) (tensorμ a b a' b')

/-- The word, with all letters in range. -/
theorem exists_word {b : Bands X} {b' : Bands Y} {f : X ⟶ Y} (h : Carries b b' f) {n : ℕ}
    (hn : b.objs.length = n) :
    ∃ vg : List (Fin (n - 1) × Bool), permuteBy (positions vg) b.tags = b'.tags ∧
      crossTo (positions vg) b.objs = ⟨b'.objs, b.iso.hom ≫ f ≫ b'.iso.inv⟩ := by
  obtain ⟨w, ht, hw⟩ := h
  exact ⟨braidWordOf n w, by rw [permuteBy_braidWordOf w (b.length_tags.trans hn), ht],
    by rw [crossTo_positions_braidWordOf w _ hn, hw]⟩

end Carries

/-- The braid of a word follows a tag which occurs once. -/
theorem toPerm_eq_of_tags {n : ℕ} {vg : List (Fin (n - 1) × Bool)} {T T' : List ℕ}
    (hT : T.length = n) (h : permuteBy (positions vg) T = T') {p p' : Fin n}
    (hp : T'[p'.val]? = T[p.val]?) (huniq : ∀ i : Fin n, T[i.val]? = T[p.val]? → i = p) :
    BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk vg)) p = p' := by
  subst hT
  have e := permuteBy_positions_ofFn vg fun i : Fin T.length => T[i.val]
  rw [List.ofFn_getElem, h] at e
  rw [e] at hp
  have hi := huniq ((BraidGroup.toPerm T.length (BraidGroup.mk T.length (FreeGroup.mk vg))).symm p')
    (by
      rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn] at hp
      rw [List.getElem?_eq_getElem (Fin.isLt _)]
      simpa using hp)
  rw [← hi, Equiv.apply_symm_apply]

end FiniteTypeFoundations.LinkedRings

end
