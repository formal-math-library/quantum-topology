/-
Products of coloured finite families in a symmetric monoidal category.
-/
import Canon.Bridge.Proofs.TQFT.Reconstruction.Labelled
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Logic.Equiv.Sum

/-!
# Products of coloured finite families

In a symmetric monoidal category let every colour have an object.  A finite family of colours has
the product of its objects, a bijection of families that respects the colours an isomorphism, and a
disjoint union of two families the product of the two.  These isomorphisms satisfy the laws of
bijections and disjoint unions of finite sets, so that morphisms between products are calculated
with as with diagrams.

## Main definitions

* `TensorReconstruction.prodObj`, `TensorReconstruction.relabel`, `TensorReconstruction.mulIso`,
  `TensorReconstruction.emptyIso`, `TensorReconstruction.box`.
-/

open CategoryTheory MonoidalCategory Canon.MonoidalElbows

noncomputable section

namespace TensorReconstruction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {G : Type} (X : G → C)
  {L L' L'' M M' : Type} [Fintype L] [Fintype L'] [Fintype L''] [Fintype M] [Fintype M']
  {N : Type}

/-- The product of the objects of a finite family of colours. -/
def prodObj (c : L → G) : C := nest (fun l => X (c l)) (Finset.univ : Finset L).toList

/-- The letters of the product of a family. -/
def stdLab (c : L → G) : Lab (fun l => X (c l)) (prodObj X c) := ⟨_, Iso.refl _⟩

variable {X}

/-- The letters of the product of a family, read in a larger family. -/
abbrev labIn {c : L → G} {d : N → G} (f : L → N) (hf : ∀ l, d (f l) = c l) :
    Lab (fun l => X (d l)) (prodObj X c) :=
  (stdLab X c).map f fun l => congrArg X (hf l)

/-- The letters read in a larger family are the image of the family. -/
theorem mem_labIn_word {c : L → G} {d : N → G} (f : L → N) (hf : ∀ l, d (f l) = c l) (x : N) :
    x ∈ (labIn (X := X) f hf).word ↔ ∃ l, f l = x := by
  simp [labIn, Lab.map, stdLab]

/-- Along an injection the letters read in a larger family are distinct. -/
theorem nodup_labIn_word {c : L → G} {d : N → G} {f : L → N} (hf : ∀ l, d (f l) = c l)
    (hi : Function.Injective f) : (labIn (X := X) f hf).word.Nodup :=
  (Finset.nodup_toList _).map hi

/-- Along an injection of a disjoint union the letters of both parts together are distinct. -/
theorem nodup_labIn_tensor {c : L → G} {c' : L' → G} {d : N → G} {f : L ⊕ L' → N}
    (hl : ∀ l, d (f (Sum.inl l)) = c l) (hr : ∀ l, d (f (Sum.inr l)) = c' l)
    (hi : Function.Injective f) :
    ((labIn (X := X) (f ∘ Sum.inl) hl).tensor (labIn (f ∘ Sum.inr) hr)).word.Nodup := by
  refine List.nodup_append.2 ⟨nodup_labIn_word hl (hi.comp Sum.inl_injective),
    nodup_labIn_word hr (hi.comp Sum.inr_injective), ?_⟩
  intro x hx y hy h
  obtain ⟨l, rfl⟩ := (mem_labIn_word _ hl x).1 hx
  obtain ⟨l', rfl⟩ := (mem_labIn_word _ hr y).1 hy
  exact Sum.inl_ne_inr (hi h)

variable [SymmetricCategory C]

/-- The isomorphism of a bijection that respects the colours. -/
def relabel {c : L → G} {c' : L' → G} (σ : L ≃ L') (h : ∀ l, c' (σ l) = c l) :
    prodObj X c ≅ prodObj X c' :=
  Lab.cohIso (labIn σ h) (stdLab X c')
    ((List.perm_ext_iff_of_nodup (nodup_labIn_word h σ.injective) (Finset.nodup_toList _)).2
      fun x => iff_of_true ((mem_labIn_word _ h x).2 (σ.surjective x)) (Finset.mem_toList.2
          (Finset.mem_univ x)))
    (nodup_labIn_word h σ.injective)

/-- The isomorphism of a bijection is coherent for the letters it carries over. -/
theorem isCoh_relabel {c : L → G} {c' : L' → G} {d : N → G} (σ : L ≃ L')
    (h : ∀ l, c' (σ l) = c l) (f : L' → N) (hf : ∀ l, d (f l) = c' l) :
    (labIn (X := X) (f ∘ σ) fun l => (hf (σ l)).trans (h l)).IsCoh (labIn f hf)
      (relabel σ h).hom :=
  (Lab.isCoh_map_map (stdLab X c) σ (fun l => congrArg X (h l)) f
    (fun l => congrArg X (hf l)) _).symm.congr_left
      ((Lab.isCoh_cohIso_hom _ _ _ _).map f fun l => congrArg X (hf l))

/-- The product of two products is that of the disjoint union. -/
def mulIso (c : L → G) (c' : L' → G) :
    prodObj X c ⊗ prodObj X c' ≅ prodObj X (Sum.elim c c') :=
  Lab.cohIso ((labIn (id ∘ Sum.inl) fun _ => rfl).tensor (labIn (id ∘ Sum.inr) fun _ => rfl))
    (stdLab X (Sum.elim c c'))
    ((List.perm_ext_iff_of_nodup
      (nodup_labIn_tensor (fun _ => rfl) (fun _ => rfl) Function.injective_id)
      (Finset.nodup_toList _)).2 fun x => by
        cases x <;> simp [Lab.tensor, Lab.map, stdLab])
    (nodup_labIn_tensor (fun _ => rfl) (fun _ => rfl) Function.injective_id)

/-- The isomorphism of a disjoint union is coherent for the letters of both parts. -/
theorem isCoh_mulIso (c : L → G) (c' : L' → G) {d : N → G} (f : L ⊕ L' → N)
    (hf : ∀ l, d (f l) = Sum.elim c c' l) :
    ((labIn (X := X) (f ∘ Sum.inl) fun l => hf (Sum.inl l)).tensor
      (labIn (f ∘ Sum.inr) fun l => hf (Sum.inr l))).IsCoh (labIn f hf) (mulIso c c').hom := by
  have h₁ := (Lab.isCoh_map_map (obj' := fun l => X (Sum.elim c c' l))
      (obj'' := fun l => X (d l)) (stdLab X c) (id ∘ Sum.inl) (fun _ => rfl) f
      (fun l => congrArg X (hf l)) fun l => congrArg X (hf (Sum.inl l))).symm
  have h₂ := (Lab.isCoh_map_map (obj' := fun l => X (Sum.elim c c' l))
      (obj'' := fun l => X (d l)) (stdLab X c') (id ∘ Sum.inr) (fun _ => rfl) f
      (fun l => congrArg X (hf l)) fun l => congrArg X (hf (Sum.inr l))).symm
  have h₃ := h₁.tensor h₂
  rw [id_tensorHom_id] at h₃
  exact (h₃.congr_left (Lab.isCoh_map_tensor f fun l => congrArg X (hf l)).symm).congr_left
    ((Lab.isCoh_cohIso_hom _ _ _ _).map f fun l => congrArg X (hf l))

/-- The product of no colours is the unit. -/
def emptyIso [IsEmpty L] (c : L → G) : prodObj X c ≅ 𝟙_ C :=
  Lab.cohIso (stdLab X c) (Lab.unit _) (by simp [stdLab, Lab.unit])
    (by simp [stdLab])

/-- The isomorphism of the empty product with the unit is coherent. -/
theorem isCoh_emptyIso [IsEmpty L] (c : L → G) {d : N → G} (f : L → N)
    (hf : ∀ l, d (f l) = c l) :
    (labIn (X := X) f hf).IsCoh (Lab.unit _) (emptyIso c).hom :=
  ((Lab.isCoh_cohIso_hom (stdLab X c) (Lab.unit _) _ _).map f
    fun l => congrArg X (hf l)).congr_right (Lab.isCoh_map_unit f _)

/-- Pointwise equal bijections give the same isomorphism. -/
theorem relabel_congr {c : L → G} {c' : L' → G} {σ τ : L ≃ L'} (e : ∀ l, σ l = τ l)
    (h : ∀ l, c' (σ l) = c l) (h' : ∀ l, c' (τ l) = c l) :
    relabel (X := X) σ h = relabel τ h' := by
  obtain rfl : σ = τ := Equiv.ext e
  rfl

/-- The identity relabels by the identity. -/
theorem relabel_refl (c : L → G) :
    (relabel (X := X) (Equiv.refl L) fun _ => rfl : prodObj X c ≅ prodObj X c) = Iso.refl _ :=
  Iso.ext (Lab.IsCoh.unique (Lab.isCoh_cohIso_hom _ _ _ _)
    (Lab.isCoh_map_id (hf := fun _ => rfl) (stdLab X c)) (nodup_labIn_word _ Function.injective_id))

/-- Bijections compose. -/
theorem relabel_trans {c : L → G} {c' : L' → G} {c'' : L'' → G} (σ : L ≃ L') (τ : L' ≃ L'')
    (h : ∀ l, c' (σ l) = c l) (h' : ∀ l, c'' (τ l) = c' l) :
    (relabel (X := X) σ h).hom ≫ (relabel τ h').hom =
      (relabel (σ.trans τ) fun l => (h' (σ l)).trans (h l)).hom :=
  Lab.IsCoh.unique ((isCoh_relabel σ h τ h').comp (Lab.isCoh_cohIso_hom _ _ _ _))
    (Lab.isCoh_cohIso_hom _ _ _ _) (nodup_labIn_word _ (σ.trans τ).injective)

/-- Disjoint unions of bijections. -/
theorem mulIso_relabel {c : L → G} {c' : L' → G} {d : M → G} {d' : M' → G} (σ : L ≃ M)
    (τ : L' ≃ M') (h : ∀ l, d (σ l) = c l) (h' : ∀ l, d' (τ l) = c' l)
    (hs : ∀ l, Sum.elim d d' (σ.sumCongr τ l) = Sum.elim c c' l) :
    ((relabel (X := X) σ h).hom ⊗ₘ (relabel τ h').hom) ≫ (mulIso d d').hom =
      (mulIso c c').hom ≫ (relabel (σ.sumCongr τ) hs).hom :=
  Lab.IsCoh.unique
    (((isCoh_relabel σ h Sum.inl fun _ => rfl).tensor
      (isCoh_relabel τ h' Sum.inr fun _ => rfl)).comp (Lab.isCoh_cohIso_hom _ _ _ _))
    ((isCoh_mulIso c c' (σ.sumCongr τ) hs).comp (Lab.isCoh_cohIso_hom _ _ _ _))
    (nodup_labIn_tensor (f := σ.sumCongr τ) (fun l => hs (Sum.inl l)) (fun l => hs (Sum.inr l))
      (σ.sumCongr τ).injective)

/-- Disjoint unions are associative. -/
theorem mulIso_assoc (c : L → G) (c' : L' → G) (c'' : L'' → G)
    (h : ∀ l, Sum.elim c (Sum.elim c' c'') (Equiv.sumAssoc L L' L'' l) =
      Sum.elim (Sum.elim c c') c'' l) :
    (mulIso (X := X) c c').hom ▷ prodObj X c'' ≫ (mulIso (Sum.elim c c') c'').hom ≫
        (relabel (Equiv.sumAssoc L L' L'') h).hom =
      (α_ _ _ _).hom ≫ prodObj X c ◁ (mulIso c' c'').hom ≫
        (mulIso c (Sum.elim c' c'')).hom := by
  rw [← tensorHom_id, ← id_tensorHom]
  let f : (L ⊕ L') ⊕ L'' → L ⊕ (L' ⊕ L'') := Equiv.sumAssoc L L' L''
  refine Lab.IsCoh.unique
    (((isCoh_mulIso c c' (f ∘ Sum.inl) fun l => h (Sum.inl l)).tensor (Lab.IsCoh.id _)).comp
      ((isCoh_mulIso (Sum.elim c c') c'' f h).comp (Lab.isCoh_cohIso_hom _ _ _ _)))
    ((Lab.isCoh_associator _ _ _).comp
      (((Lab.IsCoh.id _).tensor (isCoh_mulIso c' c'' Sum.inr fun _ => rfl)).comp
        (Lab.isCoh_cohIso_hom _ _ _ _))) ?_
  refine List.nodup_append.2 ⟨nodup_labIn_tensor (f := f ∘ Sum.inl) (fun l => h (Sum.inl
      (Sum.inl l)))
    (fun l => h (Sum.inl (Sum.inr l))) ((Equiv.injective _).comp Sum.inl_injective),
    nodup_labIn_word _ ((Equiv.injective _).comp Sum.inr_injective), ?_⟩
  intro x hx y hy e
  obtain ⟨l'', rfl⟩ := (mem_labIn_word _ _ y).1 hy
  rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨l, rfl⟩ := (mem_labIn_word _ _ x).1 hx <;>
    exact Sum.inl_ne_inr ((Equiv.sumAssoc L L' L'').injective e)

/-- Disjoint unions are symmetric. -/
theorem mulIso_comm (c : L → G) (c' : L' → G)
    (h : ∀ l, Sum.elim c' c (Equiv.sumComm L L' l) = Sum.elim c c' l) :
    (β_ (prodObj X c) (prodObj X c')).hom ≫ (mulIso c' c).hom =
      (mulIso c c').hom ≫ (relabel (Equiv.sumComm L L') h).hom :=
  Lab.IsCoh.unique ((Lab.isCoh_braiding _ _).comp (Lab.isCoh_cohIso_hom _ _ _ _))
    ((isCoh_mulIso c c' (Equiv.sumComm L L') h).comp (Lab.isCoh_cohIso_hom _ _ _ _))
    (nodup_labIn_tensor (f := Equiv.sumComm L L') (fun l => h (Sum.inl l))
      (fun l => h (Sum.inr l)) (Equiv.injective _))

/-- A family without members on the left. -/
theorem mulIso_emptyLeft [IsEmpty L] (c : L → G) (c' : L' → G)
    (h : ∀ l, c' (Equiv.emptySum L L' l) = Sum.elim c c' l) :
    (mulIso (X := X) c c').hom ≫ (relabel (Equiv.emptySum L L') h).hom =
      (emptyIso c).hom ▷ prodObj X c' ≫ (λ_ _).hom := by
  rw [← tensorHom_id]
  exact Lab.IsCoh.unique
    ((isCoh_mulIso c c' (Equiv.emptySum L L') h).comp (Lab.isCoh_cohIso_hom _ _ _ _))
    (((isCoh_emptyIso c (Equiv.emptySum L L' ∘ Sum.inl) fun l => isEmptyElim l).tensor
      (Lab.IsCoh.id _)).comp ((Lab.isCoh_leftUnitor _).congr_right
        (Lab.isCoh_map_id (hf := fun _ => rfl) (stdLab X c'))))
    (nodup_labIn_tensor (f := Equiv.emptySum L L') (fun l => h (Sum.inl l))
      (fun l => h (Sum.inr l)) (Equiv.injective _))

/-- A family without members on the right. -/
theorem mulIso_emptyRight [IsEmpty L'] (c : L → G) (c' : L' → G)
    (h : ∀ l, c (Equiv.sumEmpty L L' l) = Sum.elim c c' l) :
    (mulIso (X := X) c c').hom ≫ (relabel (Equiv.sumEmpty L L') h).hom =
      prodObj X c ◁ (emptyIso c').hom ≫ (ρ_ _).hom := by
  rw [← id_tensorHom]
  exact Lab.IsCoh.unique
    ((isCoh_mulIso c c' (Equiv.sumEmpty L L') h).comp (Lab.isCoh_cohIso_hom _ _ _ _))
    (((Lab.IsCoh.id _).tensor
      (isCoh_emptyIso c' (Equiv.sumEmpty L L' ∘ Sum.inr) fun l => isEmptyElim l)).comp
        ((Lab.isCoh_rightUnitor _).congr_right (Lab.isCoh_map_id (hf := fun _ => rfl)
            (stdLab X c))))
    (nodup_labIn_tensor (f := Equiv.sumEmpty L L') (fun l => h (Sum.inl l))
      (fun l => h (Sum.inr l)) (Equiv.injective _))

/-! ### Morphisms side by side -/

/-- Two morphisms side by side. -/
def box {c : L → G} {d : M → G} {c' : L' → G} {d' : M' → G} (f : prodObj X c ⟶ prodObj X d)
    (g : prodObj X c' ⟶ prodObj X d') :
    prodObj X (Sum.elim c c') ⟶ prodObj X (Sum.elim d d') :=
  (mulIso c c').inv ≫ (f ⊗ₘ g) ≫ (mulIso d d').hom

/-- Two identities side by side are the identity. -/
theorem box_id (c : L → G) (c' : L' → G) :
    box (𝟙 (prodObj X c)) (𝟙 (prodObj X c')) = 𝟙 (prodObj X (Sum.elim c c')) := by
  simp [box]

/-- Side by side commutes with composition. -/
@[reassoc]
theorem box_comp {R R' : Type} [Fintype R] [Fintype R'] {c : L → G} {d : M → G} {e : R → G}
    {c' : L' → G} {d' : M' → G} {e' : R' → G} (f : prodObj X c ⟶ prodObj X d)
    (f₂ : prodObj X d ⟶ prodObj X e) (g : prodObj X c' ⟶ prodObj X d')
    (g₂ : prodObj X d' ⟶ prodObj X e') :
    box f g ≫ box f₂ g₂ = box (f ≫ f₂) (g ≫ g₂) := by
  simp [box, tensorHom_comp_tensorHom_assoc]

/-- Two relabellings side by side are the relabelling of the disjoint union. -/
theorem box_relabel {c : L → G} {c' : L' → G} {d : M → G} {d' : M' → G} (σ : L ≃ M) (τ : L' ≃ M')
    (h : ∀ l, d (σ l) = c l) (h' : ∀ l, d' (τ l) = c' l)
    (hs : ∀ l, Sum.elim d d' (σ.sumCongr τ l) = Sum.elim c c' l) :
    box (relabel (X := X) σ h).hom (relabel τ h').hom = (relabel (σ.sumCongr τ) hs).hom := by
  rw [box, mulIso_relabel σ τ h h' hs, Iso.inv_hom_id_assoc]

end TensorReconstruction
