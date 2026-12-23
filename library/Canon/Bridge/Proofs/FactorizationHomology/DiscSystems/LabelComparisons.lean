/-
Comparisons along changes of labels followed by comparisons.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Comparisons
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.LabelChange

/-!
# Composing changes of labels with comparisons

A comparison along a functor of labels into values followed by a functor, and a comparison of
those values along that functor, compose.

## Main definitions

* `DiscSystem.LabelComparison.compComparison`: the composite.
-/

open CategoryTheory MonoidalCategory Canon DiscConfiguration

noncomputable section

namespace FactorizationHomology.Bridge.DiscSystem.LabelComparison

universe uY uA vA uB vB uE vE uF vF

variable {S : DiscSystem.{uY}} {A : Type uA} [Category.{vA} A] [MonoidalCategory A] {B : Type uB}
  [Category.{vB} B] [MonoidalCategory B] {E : Type uE} [Category.{vE} E] {E' : Type uF}
  [Category.{vF} E'] {V : Value S A E'} {V' : Value S B E} {V'' : Value S B E'} {O : Ops V}
  {O' : Ops V'} {O'' : Ops V''} {F : A ⥤ B} [F.OplaxMonoidal] {Ψ : E ⥤ E'}

omit [MonoidalCategory A] [MonoidalCategory B] [F.OplaxMonoidal] in
theorem comp_square {a b a' b' a'' b'' : E'} {f : a ⟶ b} {l : a ⟶ a'} {l' : b ⟶ b'}
    {g : a' ⟶ b'} {k : a' ⟶ a''} {k' : b' ⟶ b''} {g' : a'' ⟶ b''} {c : a'' ⟶ a''}
    (h₁ : f ≫ l' = l ≫ g) (h₂ : g ≫ k' = k ≫ c ≫ g') (hc : c = 𝟙 _) :
    f ≫ l' ≫ k' ≫ 𝟙 _ = (l ≫ k ≫ 𝟙 _) ≫ g' := by
  subst hc
  simp [reassoc_of% h₁, h₂]

omit [MonoidalCategory A] [MonoidalCategory B] [F.OplaxMonoidal] in
theorem comp_square_map {a b a' b' a'' b'' d' d'' : E'} {f : a ⟶ b} {l : a ⟶ a'} {l' : b ⟶ b'}
    {m' : b' ⟶ d'} {g : a' ⟶ d'} {k : a' ⟶ a''} {k' : b' ⟶ b''} {kd : d' ⟶ d''}
    {m'' : b'' ⟶ d''} {g' : a'' ⟶ d''} {c : a'' ⟶ a''}
    (h₁ : f ≫ l' ≫ m' = l ≫ g) (hn : m' ≫ kd = k' ≫ m'') (h₂ : g ≫ kd = k ≫ c ≫ g')
    (hc : c = 𝟙 _) : f ≫ (l' ≫ k' ≫ 𝟙 _) ≫ m'' = (l ≫ k ≫ 𝟙 _) ≫ g' := by
  subst hc
  simp only [Category.comp_id, Category.id_comp, Category.assoc] at h₂ ⊢
  rw [← hn, reassoc_of% h₁, h₂]

/-- A comparison along a functor of labels, followed by a comparison. -/
def compComparison (lam : LabelComparison O (O'.postcomp Ψ) F)
    (κ : Comparison O' O'' (Map.id S) Ψ) : LabelComparison O O'' F where
  app r := lam.app r ≪≫ Functor.isoWhiskerRight (κ.app r ≪≫ (Value.idMapIso V'' r).symm)
    ((Functor.whiskeringLeft _ _ E').obj (piMap F r))
  relabel_comm τ e X :=
    comp_square (lam.relabel_comm τ e X) (κ.relabel_comm τ e ((piMap F _).obj X)) rfl
  fuse_comm e X :=
    comp_square_map (lam.fuse_comm e X) (((κ.app _).hom.app ⟨e⟩).naturality _)
      (κ.fuse_comm e ((piMap F _).obj X)) rfl
  unit_comm e X :=
    comp_square_map (lam.unit_comm e X) (((κ.app _).hom.app ⟨e⟩).naturality _)
      (κ.unit_comm e ((piMap F _).obj X)) rfl

end FactorizationHomology.Bridge.DiscSystem.LabelComparison

end
