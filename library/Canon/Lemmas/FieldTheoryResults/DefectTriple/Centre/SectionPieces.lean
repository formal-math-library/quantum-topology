/-
Extension of families given on two pieces.
-/
import Canon.Lemmas.InfinityCat.MappingSimplexExtension
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Transport

/-!
# Families given on two pieces

If the images of two monomorphisms generate their target by an inner anodyne extension, families
over an inner fibration given on the two pieces, and on the whole target over part of the
parameters, extend.

## Main results

* `FieldTheoryResults.DefectTriple.exists_extension_of_pieces`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- Families given on two pieces which generate by an inner anodyne extension, and over part of
the parameters, extend. -/
theorem exists_extension_of_pieces {A B N S V T₀ T : SSet.{u}} {q : V ⟶ S} [InnerFibration q]
    (a : A ⟶ N) (b : B ⟶ N) [Mono a] [Mono b]
    (h : innerAnodyneExtensions (Subcomplex.range a ⊔ Subcomplex.range b).ι) (v : N ⟶ S)
    (i : T₀ ⟶ T) [Mono i] (f : A ⊗ T ⟶ V) (g : B ⊗ T ⟶ V) (f₀ : N ⊗ T₀ ⟶ V)
    (hfg : ∀ d x y t, a.app d x = b.app d y → f.app d (x, t) = g.app d (y, t))
    (hfi : a ▷ T₀ ≫ f₀ = A ◁ i ≫ f) (hgi : b ▷ T₀ ≫ f₀ = B ◁ i ≫ g)
    (hf : f ≫ q = fst A T ≫ a ≫ v) (hg : g ≫ q = fst B T ≫ b ≫ v)
    (hf₀ : f₀ ≫ q = fst N T₀ ≫ v) :
    ∃ F : N ⊗ T ⟶ V, F ≫ q = fst N T ≫ v ∧ a ▷ T ≫ F = f ∧ b ▷ T ≫ F = g ∧ N ◁ i ≫ F = f₀ := by
  have := mono_whiskerRight (m := a) T
  have := mono_whiskerRight (m := b) T
  have hi : Mono (N ◁ i) := (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2
    fun z z' e => Prod.ext (congrArg (fun p => p.1) e :)
      ((mono_iff_injective (i.app d)).1 inferInstance (congrArg (fun p => p.2) e :))
  let Pa : (N ⊗ T).Subcomplex := Subcomplex.range (a ▷ T)
  let P : (N ⊗ T).Subcomplex := Pa ⊔ Subcomplex.range (b ▷ T)
  obtain ⟨g₁, hg₁, hg₁'⟩ := exists_desc_sup_range Pa (b ▷ T)
    (inv (Subcomplex.toRange (a ▷ T)) ≫ f) g (fun d z hz => by
      obtain ⟨y, t⟩ := z
      obtain ⟨⟨x, t'⟩, hx⟩ := id hz
      obtain ⟨hxy, rfl⟩ : a.app d x = b.app d y ∧ t' = t :=
        ⟨congrArg (fun p => p.1) hx, congrArg (fun p => p.2) hx⟩
      refine Eq.trans ?_ (hfg d x y t' hxy)
      have := congrArg (fun φ => φ.app d (x, t'))
        (IsIso.hom_inv_id_assoc (Subcomplex.toRange (a ▷ T)) f)
      refine Eq.trans (congrArg ((inv (Subcomplex.toRange (a ▷ T)) ≫ f).app d) ?_) this
      exact Subtype.ext hx.symm)
    fun d z z' hz _ => (mono_iff_injective ((b ▷ T).app d)).1 inferInstance hz
  have hg₁a : ∀ d x t, g₁.app d ⟨(a.app d x, t), Or.inl ⟨(x, t), rfl⟩⟩ = f.app d (x, t) :=
    fun d x t => (hg₁ d _ ⟨(x, t), rfl⟩).trans (congrArg (fun φ => φ.app d (x, t))
      (IsIso.hom_inv_id_assoc (Subcomplex.toRange (a ▷ T)) f))
  obtain ⟨g₂, hg₂, hg₂'⟩ := exists_desc_sup_range P (N ◁ i) g₁ f₀ (fun d z hz => by
      obtain ⟨x, t⟩ := z
      rcases id hz with ⟨⟨y, t'⟩, hy⟩ | ⟨⟨y, t'⟩, hy⟩
      · obtain ⟨hyx, rfl⟩ : a.app d y = x ∧ t' = i.app d t :=
          ⟨congrArg (fun p => p.1) hy, congrArg (fun p => p.2) hy⟩
        subst hyx
        exact (hg₁a d y _).trans (congrArg (fun φ => φ.app d (y, t)) hfi).symm
      · obtain ⟨hyx, rfl⟩ : b.app d y = x ∧ t' = i.app d t :=
          ⟨congrArg (fun p => p.1) hy, congrArg (fun p => p.2) hy⟩
        subst hyx
        exact (hg₁' d (y, _)).trans (congrArg (fun φ => φ.app d (y, t)) hgi).symm)
    fun d z z' hz _ => (mono_iff_injective ((N ◁ i).app d)).1 inferInstance hz
  let U : (N ⊗ T).Subcomplex := P ⊔ Subcomplex.range (N ◁ i)
  have hU : U = (Subcomplex.range a ⊔ Subcomplex.range b).unionProd (Subcomplex.range i) := by
    refine le_antisymm (fun d z hz => (Subcomplex.mem_unionProd_iff _ _ z).2 ?_) fun d z hz => ?_
    · rcases hz with (⟨y, rfl⟩ | ⟨y, rfl⟩) | ⟨y, rfl⟩
      · exact Or.inr (Or.inl ⟨y.1, rfl⟩)
      · exact Or.inr (Or.inr ⟨y.1, rfl⟩)
      · exact Or.inl ⟨y.2, rfl⟩
    · rcases (Subcomplex.mem_unionProd_iff _ _ z).1 hz with ⟨t, ht⟩ | ⟨x, hx⟩ | ⟨x, hx⟩
      · exact Or.inr ⟨(z.1, t), Prod.ext rfl ht⟩
      · exact Or.inl (Or.inl ⟨(x, z.2), Prod.ext hx rfl⟩)
      · exact Or.inl (Or.inr ⟨(x, z.2), Prod.ext hx rfl⟩)
  have hanodyne : innerAnodyneExtensions U.ι :=
    hU ▸ innerAnodyneExtensions_unionProd_ι' _ _ h
  have := hanodyne q (mem_innerFibrations q)
  have sq : CommSq g₂ U.ι q (fst N T ≫ v) := ⟨by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨z, hz⟩ => ?_
    rcases id hz with (⟨⟨y, t⟩, rfl⟩ | ⟨⟨y, t⟩, rfl⟩) | ⟨⟨y, t⟩, rfl⟩
    · exact (congrArg (q.app d) ((hg₂ d _ (Or.inl ⟨(y, t), rfl⟩)).trans (hg₁a d y t))).trans
        (congrArg (fun φ => φ.app d (y, t)) hf)
    · exact (congrArg (q.app d) ((hg₂ d _ (Or.inr ⟨(y, t), rfl⟩)).trans (hg₁' d (y, t)))).trans
        (congrArg (fun φ => φ.app d (y, t)) hg)
    · exact (congrArg (q.app d) (hg₂' d (y, t))).trans
        (congrArg (fun φ => φ.app d (y, t)) hf₀)⟩
  have hval : ∀ d (z : (U : SSet.{u}).obj d), sq.lift.app d z.1 = g₂.app d z := fun d z =>
    congrArg (fun φ => φ.app d z) sq.fac_left
  refine ⟨sq.lift, sq.fac_right, ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨y, t⟩ => ?_
    exact (hval d ⟨(a.app d y, t), Or.inl (Or.inl ⟨(y, t), rfl⟩)⟩).trans
      ((hg₂ d _ _).trans (hg₁a d y t))
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨y, t⟩ => ?_
    exact (hval d ⟨(b.app d y, t), Or.inl (Or.inr ⟨(y, t), rfl⟩)⟩).trans
      ((hg₂ d _ _).trans (hg₁' d (y, t)))
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨y, t⟩ => ?_
    exact (hval d ⟨(y, i.app d t), Or.inr ⟨(y, t), rfl⟩⟩).trans (hg₂' d (y, t))

end FieldTheoryResults.DefectTriple

end
