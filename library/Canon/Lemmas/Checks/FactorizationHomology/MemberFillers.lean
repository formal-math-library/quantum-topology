/-
Maps into families of objects with given objects for the marked members.
-/
import Canon.Lemmas.StratifiedFactorization.MembersExtension

/-!
# Families of objects with given members

A map into the families of objects of `E`, with a marking of it, has the marked members, a map into
`E`.  A map into families on a part of `W` extends to `W` with given objects for marked members over
all of `W`, if every other marked member outside the part lies on exactly one of these.

## Main definitions and results

* `BManifold.memberAlong`: the marked members of a map into families.
* `BManifold.exists_extension_of_fillers`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet

noncomputable section

namespace BManifold

variable {O M C E A W : SSet.{1}} {π : M ⟶ O} {mem : M ⟶ C} {f : E ⟶ C}

/-- The families of a map to families, with marked members. -/
def markedAlong (x : A ⟶ alongMembers π mem f) (μ : A ⟶ M)
    (h : μ ≫ π = x ≫ alongMembers.toBase π mem f) : A ⟶ marked π mem f where
  app d := ↾fun u => ⟨(x.app d u, μ.app d u), ConcreteCategory.congr_hom (congr_app h d) u⟩
  naturality _ _ η := ConcreteCategory.hom_ext _ _ fun u => Subtype.ext
    (Prod.ext (NatTrans.naturality_apply x η u) (NatTrans.naturality_apply μ η u))

/-- The marked members of a map to families, as objects of `E`. -/
def memberAlong (x : A ⟶ alongMembers π mem f) (μ : A ⟶ M)
    (h : μ ≫ π = x ≫ alongMembers.toBase π mem f) : A ⟶ E :=
  markedAlong x μ h ≫ marked.member π mem f

/-- The marked members lie over the given ones. -/
theorem memberAlong_comp (x : A ⟶ alongMembers π mem f) (μ : A ⟶ M)
    (h : μ ≫ π = x ≫ alongMembers.toBase π mem f) : memberAlong x μ h ≫ f = μ ≫ mem :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun u => (x.app d u).over _ _ _

/-- The marked members of a restriction. -/
theorem comp_memberAlong {A' : SSet.{1}} (j : A' ⟶ A) (x : A ⟶ alongMembers π mem f) (μ : A ⟶ M)
    (h : μ ≫ π = x ≫ alongMembers.toBase π mem f) :
    j ≫ memberAlong x μ h =
      memberAlong (j ≫ x) (j ≫ μ) (by rw [Category.assoc, h, Category.assoc]) :=
  rfl

/-- The marked members of equal maps with equal marks agree. -/
theorem memberAlong_congr {x x' : A ⟶ alongMembers π mem f} {μ μ' : A ⟶ M} (hx : x = x')
    (hμ : μ = μ') (h : μ ≫ π = x ≫ alongMembers.toBase π mem f)
    (h' : μ' ≫ π = x' ≫ alongMembers.toBase π mem f) :
    memberAlong x μ h = memberAlong x' μ' h' := by
  subst hx hμ
  rfl

variable {τ : W ⟶ O} {W₀ : W.Subcomplex} {ι : Type 1} {μ : ι → (W ⟶ M)}

open Classical in
/-- If each marked member outside `W₀` lies on exactly one of a family of marked members over all
of `W`, then a map into families extends from `W₀`, with given objects for these members. -/
theorem exists_extension_of_fillers (hμ : ∀ T, μ T ≫ π = τ)
    (hex : ∀ {d} (w : (markedOver π τ : SSet.{1}).obj d), w.1.1 ∉ W₀.obj d →
      ∃! T, (μ T).app d w.1.1 = w.1.2)
    (x₀ : (W₀ : SSet.{1}) ⟶ alongMembers π mem f)
    (h : x₀ ≫ alongMembers.toBase π mem f = W₀.ι ≫ τ) (G : ι → (W ⟶ E))
    (hG : ∀ T, G T ≫ f = μ T ≫ mem)
    (hG₀ : ∀ T, W₀.ι ≫ G T = memberAlong x₀ (W₀.ι ≫ μ T) (by rw [Category.assoc, hμ, h])) :
    ∃ (x : W ⟶ alongMembers π mem f) (hx : x ≫ alongMembers.toBase π mem f = τ),
      W₀.ι ≫ x = x₀ ∧ ∀ T, memberAlong x (μ T) ((hμ T).trans hx.symm) = G T := by
  let g₀ := memberValue π mem f τ W₀ x₀ h
  have hg₀ := memberValue_over π mem f τ W₀ x₀ h
  let val : ∀ d, (markedOver π τ : SSet.{1}).obj d → E.obj d := fun d w =>
    if hw : w.1.1 ∈ W₀.obj d then g₀.app d ⟨w.1, w.2, hw⟩
    else (G (hex w hw).exists.choose).app d w.1.1
  have hval : ∀ {d} T (w : (markedOver π τ : SSet.{1}).obj d),
      (μ T).app d w.1.1 = w.1.2 → val d w = (G T).app d w.1.1 := fun {d} T w hT => by
    by_cases hw : w.1.1 ∈ W₀.obj d
    · refine (dif_pos hw).trans ?_
      obtain ⟨⟨w, m⟩, hm⟩ := w
      obtain rfl : (μ T).app d w = m := hT
      exact (ConcreteCategory.congr_hom (congr_app (hG₀ T) d) ⟨w, hw⟩).symm
    · refine (dif_neg hw).trans ?_
      rw [(hex w hw).unique (hex w hw).exists.choose_spec hT]
  let g : (markedOver π τ : SSet.{1}) ⟶ E :=
    { app := fun d => ↾val d
      naturality := fun d d' η => by
        refine ConcreteCategory.hom_ext _ _ fun w => ?_
        change val d' ((markedOver π τ : SSet.{1}).map η w) = E.map η (val d w)
        by_cases hw : w.1.1 ∈ W₀.obj d
        · dsimp only [val]
          rw [dif_pos hw, dif_pos (show ((markedOver π τ : SSet.{1}).map η w).1.1 ∈ _ from
            W₀.map η hw)]
          exact NatTrans.naturality_apply g₀ η ⟨w.1, w.2, hw⟩
        · obtain ⟨T, hT, -⟩ := hex w hw
          rw [hval T w hT, hval T ((markedOver π τ : SSet.{1}).map η w)
            ((NatTrans.naturality_apply (μ T) η w.1.1).trans (congrArg (M.map η) hT))]
          exact NatTrans.naturality_apply (G T) η w.1.1 }
  have hg : g ≫ f = Subcomplex.ι _ ≫ snd W M ≫ mem := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun w => ?_
    change f.app d (val d w) = mem.app d w.1.2
    by_cases hw : w.1.1 ∈ W₀.obj d
    · dsimp only [val]
      rw [dif_pos hw]
      exact ConcreteCategory.congr_hom (congr_app hg₀ d) ⟨w.1, w.2, hw⟩
    · obtain ⟨T, hT, -⟩ := hex w hw
      rw [hval T w hT]
      exact (ConcreteCategory.congr_hom (congr_app (hG T) d) w.1.1).trans
        (congrArg (mem.app d) hT)
  let x : W ⟶ alongMembers π mem f :=
    { app := fun n => ↾fun w => ⟨τ.app n w,
        fun _ θ m hm => g.app _ ⟨(W.map θ w, m), hm.trans (NatTrans.naturality_apply τ θ w).symm⟩,
        fun _ l θ η m hm _ => by
          refine Eq.trans ?_ (NatTrans.naturality_apply g η
            ⟨(W.map θ w, m), hm.trans (NatTrans.naturality_apply τ θ w).symm⟩)
          exact congrArg (g.app l) (Subtype.ext (Prod.ext (Functor.map_comp_apply W θ η w) rfl)),
        fun k _ _ _ => ConcreteCategory.congr_hom (congr_app hg k) _⟩,
      naturality := fun _ l η => by
        refine ConcreteCategory.hom_ext _ _ fun w => Members.ext' ?_ fun k θ m e e' => ?_
        · exact NatTrans.naturality_apply τ η w
        · exact congrArg (g.app k)
            (Subtype.ext (Prod.ext (Functor.map_comp_apply W η θ w).symm rfl)) }
  refine ⟨x, rfl, ?_, fun T => SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun w => ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun w => Members.ext'
      (ConcreteCategory.congr_hom (congr_app h d) w).symm fun k θ m e e' => ?_
    refine (dif_pos (W₀.map θ w.2)).trans ?_
    have key : ∀ (y : Members π mem f k) (hy : π.app k m = O.map (𝟙 k) y.base),
        y = Members.restrict θ (x₀.app d w) → y.lift (𝟙 k) m hy = (x₀.app d w).lift θ m e' := by
      rintro _ hy rfl
      exact Members.lift_congr _ (Category.comp_id θ) _ _ _
    exact key _ _ (NatTrans.naturality_apply x₀ θ w)
  · refine (hval T ⟨(W.map (𝟙 d) w, (μ T).app d w), _⟩ ?_).trans ?_
    · exact congrArg ((μ T).app d) (Functor.map_id_apply W d w)
    · exact congrArg ((G T).app d) (Functor.map_id_apply W d w)

end BManifold
