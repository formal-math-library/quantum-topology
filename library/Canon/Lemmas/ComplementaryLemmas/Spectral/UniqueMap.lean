import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.FunctorSmallColimits
import Canon.Lemmas.InfinityCat.LocalizationProducts
import Canon.Lemmas.InfinityCat.PointedObjectsZero
import Canon.Lemmas.InfinityCat.PrLDuality.InvertibleExtension
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Objects with a unique map between them

For two objects `x` and `y` of an infinity-category the space of maps from `x` to `y` is
contractible exactly when every boundary of a simplex that starts at `x` and ends at `y` extends to
the simplex. This is studied for functors: if `x` inverts the arrows of a transformation from `e` to
the identity, then maps from `x` to `y` are determined by the values of `y` at the image of `e`, and
there is exactly one if these values are final.

## Main results

* `ComplementaryLemmas.HasUniqueMap`: there is a unique map from `x` to `y`.
* `ComplementaryLemmas.HasUniqueMap.isUniversalArrow`: universal arrows between such objects.
* `ComplementaryLemmas.HasUniqueMap.of_contraction`: functors of two variables.
* `ComplementaryLemmas.HasUniqueMap.nonempty_edge_of_contraction`: maps that factor through a final object.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas

/-- Every boundary of a simplex that starts at `x` and ends at `y` extends to the simplex, so
that the space of maps from `x` to `y` is contractible. -/
def HasUniqueMap {X : SSet.{u}} (x y : X _⦋0⦌) : Prop :=
  ∀ (n : ℕ) (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ X), σ.app _ (boundaryVertex n 0) = x →
    σ.app _ (boundaryVertex n (Fin.last (n + 1))) = y → ∃ τ : Δ[n + 1] ⟶ X, ∂Δ[n + 1].ι ≫ τ = σ

namespace HasUniqueMap

variable {X : SSet.{u}}

/-- There is a map. -/
theorem nonempty_edge {x y : X _⦋0⦌} (h : HasUniqueMap x y) : Nonempty (Edge x y) := by
  obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one (X := X) x y
  exact (boundary_one_extension_iff σ).1 (h 0 σ h₀ h₁) |>.map fun E =>
    Edge.mk E.edge (E.src_eq.trans h₀) (E.tgt_eq.trans h₁)

/-- Reversal of all simplices exchanges the two ends. -/
theorem reverse {x y : X _⦋0⦌} (h : HasUniqueMap x y) :
    HasUniqueMap (X := X.op) (opObjEquiv.symm y) (opObjEquiv.symm x) := by
  intro n σ h₀ h₁
  obtain ⟨τ, hτ⟩ := h n (boundaryReverse σ ≫ opFunctorCompOpFunctorIso.hom.app X) (by
    change opObjEquiv (opObjEquiv ((boundaryReverse σ).app _ (boundaryVertex n _))) = x
    rw [boundaryReverse_app_vertex, Fin.rev_zero, h₁]
    rfl) (by
    change opObjEquiv (opObjEquiv ((boundaryReverse σ).app _ (boundaryVertex n _))) = y
    rw [boundaryReverse_app_vertex, Fin.rev_last, h₀]
    rfl)
  refine ⟨simplexReverse τ, ?_⟩
  rw [boundary_ι_comp_simplexReverse, hτ]
  ext m z
  refine congrArg (σ.app m) (Subtype.ext ?_)
  exact (congrArg stdSimplex.objEquiv.symm (SimplexCategory.rev_map_rev_map _)).trans
    (stdSimplex.objEquiv.symm_apply_apply _)

/-- A family of maps from `x` to objects `g b` with a unique map from `x` is determined up to
homotopy: it extends from a simplicial subset. -/
theorem exists_cylinder {B : SSet.{u}} (S : B.Subcomplex) {x : X _⦋0⦌} {g : B ⟶ X}
    (h : ∀ b, HasUniqueMap x (g.app _ b)) (H : (S : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ H = SSet.const x) (h₁ : ι₁ ≫ H = S.ι ≫ g) :
    ∃ F : B ⊗ Δ[1] ⟶ X, (S.ι ▷ Δ[1]) ≫ F = H ∧ ι₀ ≫ F = SSet.const x ∧ ι₁ ≫ F = g := by
  have hT := fun (Y : SSet.{u}) (φ ψ : Y ⟶ Δ[0]) ↦ stdSimplex.isTerminalObj₀.hom_ext φ ψ
  obtain ⟨e, -, he₀, he₁, hext⟩ := exists_glued_cylinder
    (π := stdSimplex.isTerminalObj₀.from X) S H (SSet.const x) g (h₀.trans (comp_const _ _).symm) h₁
    (stdSimplex.isTerminalObj₀.from _) (hT _ _ _) (hT _ _ _) (hT _ _ _)
  obtain ⟨F, hF, -⟩ := EdgeExtension.exists_lift_of_boundaries
    (A := S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)) (stdSimplex.isTerminalObj₀.from X)
    (fun y => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ])))
    e (stdSimplex.isTerminalObj₀.from _) (hT _ _ _) fun n b _ hb a _ ha => by
      have hend := endpoints_of_notMem_boundary fun h' =>
        hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h'))
      obtain ⟨τ, hτ⟩ := h (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b.1) n a
        ((ha 0).trans ((he₀ _ _ (SSet.stdSimplex.ext _ _ fun _ => hend.1)).trans
          (SSet.const_app_vertex _ _)))
        ((ha _).trans (he₁ _ _ (SSet.stdSimplex.ext _ _ fun _ => hend.2)))
      exact ⟨τ, hτ, hT _ _ _⟩
  exact ⟨F, hext F hF⟩

variable {C D : SSet.{u}}

/-- **Universal arrows between objects with unique maps.** If `d` is initial and there is a unique
map from `c` to every value of `G`, then every arrow from `c` to `G d` is universal. -/
theorem isUniversalArrow [Quasicategory C] [Quasicategory D] {G : D ⟶ C} {c : C _⦋0⦌} {d : D _⦋0⦌}
    (hd : IsStronglyInitial d) (h : ∀ y, HasUniqueMap c (G.app _ y)) (e : Edge c (G.app _ d)) :
    IsUniversalArrow G e := by
  refine underObjects.isUniversalArrow_of_isStronglyInitial fun n σ hσ => ?_
  obtain ⟨τ, hτ⟩ := hd n (σ ≫ underObjects.base G c)
    ((congrArg ((underObjects.base G c).app _) hσ).trans (underObjects.base_ofEdge e))
  obtain ⟨F, hF, hF₀, hF₁⟩ := exists_cylinder (g := τ ≫ G) ∂Δ[n + 1] (fun b => h (τ.app _ b))
    (underObjects.homotopy σ) (underObjects.homotopy_ends σ).1
    ((underObjects.homotopy_ends σ).2.trans (by rw [← hτ, Category.assoc]))
  exact ⟨underObjects.mk τ F hF₀ hF₁, underObjects.hom_ext
    (by rw [Category.assoc, underObjects.mk_base, hτ])
    (by rw [underObjects.homotopy_comp, underObjects.homotopy_mk, hF])⟩

section Functors

variable {A K X : SSet.{u}}

/-- The values of a family of functors with two variables. -/
theorem comp_homOfVertex {T Z : SSet.{u}} (σ : T ⟶ (ihom A).obj ((ihom K).obj X)) (a : A _⦋0⦌)
    (t : T _⦋0⦌) (f : Z ⟶ K) : f ≫ homOfVertex ((homOfVertex (σ.app _ t)).app _ a) =
      lift f (SSet.const ((a, t) : (A ⊗ T : SSet.{u}) _⦋0⦌)) ≫ uncurry (uncurry σ) := by
  rw [homOfVertex_app_eq, homOfVertex_app_eq, uncurry_natural_left]
  simp only [lift_whiskerLeft_assoc, comp_lift_assoc, Category.comp_id]
  rfl

/-- The values of a family of functors with two variables on vertices. -/
theorem app_vertex {T : SSet.{u}} (σ : T ⟶ (ihom A).obj ((ihom K).obj X)) (a : A _⦋0⦌)
    (t : T _⦋0⦌) (k : K _⦋0⦌) : (homOfVertex ((homOfVertex (σ.app _ t)).app _ a)).app _ k =
      (uncurry (uncurry σ)).app (op ⦋0⦌) (k, (a, t)) :=
  (congrArg (fun f => f.app (op ⦋0⦌) k) (comp_homOfVertex σ a t (𝟙 K))).trans
    (congrArg (fun p : (A ⊗ T : SSet.{u}) _⦋0⦌ => (uncurry (uncurry σ)).app (op ⦋0⦌) (k, p))
      (SSet.const_app_vertex (Y := A ⊗ T) (a, t) k))

variable [Quasicategory X]

/-- **Functors that only depend on the values at a retract.** Let `c` be a transformation from a
map `e` to the identity of `K`. Between functors of two variables `x` and `y` there is a unique map
if `x` inverts the arrows of `c` and the values of `y` at the image of `e` are final. -/
theorem of_contraction {e : K ⟶ K} (c : K ⊗ Δ[1] ⟶ K) (h₀ : ι₀ ≫ c = e) (h₁ : ι₁ ≫ c = 𝟙 K)
    {x y : ((ihom A).obj ((ihom K).obj X)) _⦋0⦌}
    (hx : ∀ a k, X.IsInvertibleEdge ((homOfVertex ((homOfVertex x).app _ a)).app _
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c))))
    (hy : ∀ a k, IsStronglyFinal ((homOfVertex ((homOfVertex y).app _ a)).app _ (e.app _ k))) :
    HasUniqueMap x y := by
  intro n σ hσx hσy
  let B : SSet.{u} := K ⊗ (A ⊗ Δ[n + 1])
  let S : B.Subcomplex := (⊤ : K.Subcomplex).prod ((⊤ : A.Subcomplex).prod ∂Δ[n + 1])
  let s : K ⊗ (A ⊗ (∂Δ[n + 1] : SSet.{u})) ⟶ X := uncurry (uncurry σ)
  have hbd : ∀ v : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      v ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := fun v => by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  have hS : ∀ b : B _⦋0⦌, b ∈ S.obj (op ⦋0⦌) := fun b => ⟨trivial, trivial, hbd _⟩
  let r : (S : SSet.{u}) ⟶ K ⊗ (A ⊗ (∂Δ[n + 1] : SSet.{u})) :=
    { app := fun _ => ↾fun b => (b.1.1, b.1.2.1, ⟨b.1.2.2, b.2.2.2⟩)
      naturality := fun _ _ _ => rfl }
  have hvert : ∀ {m : ℕ} (b : B _⦋m + 1⦌), b ∉ S.obj (op ⦋m + 1⦌) →
      ∀ (i : Fin (m + 2)) (j : Fin (n + 2)), (i = 0 ∧ j = 0 ∨ i = Fin.last _ ∧ j = Fin.last _) →
      (⟨((Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ i).op b.2.2), hbd _⟩ :
        (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) = boundaryVertex n j := by
    intro m b hb i j hij
    have hsurj : Function.Surjective (stdSimplex.asOrderHom b.2.2) := by
      by_contra h
      exact hb ⟨trivial, trivial, h⟩
    refine Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => ?_)
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨l, hl⟩ := hsurj 0
      exact le_antisymm (((stdSimplex.asOrderHom b.2.2).monotone (Fin.zero_le l)).trans hl.le)
        (Fin.zero_le _)
    · obtain ⟨l, hl⟩ := hsurj (Fin.last _)
      exact le_antisymm (Fin.le_last _)
        (hl.symm.le.trans ((stdSimplex.asOrderHom b.2.2).monotone (Fin.le_last l)))
  obtain ⟨z, hz⟩ := exists_extension_of_isStronglyFinal S hS (r ≫ e ▷ _ ≫ s) fun m b _ hb => by
    let a := A.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.2.1
    let k := K.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.1
    let v : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := ⟨(Δ[n + 1] : SSet.{u}).map
      (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.2.2, hbd _⟩
    have hv : σ.app _ v = y := (congrArg (σ.app _) (hvert b hb _ _ (Or.inr ⟨rfl, rfl⟩))).trans hσy
    refine (congrArg IsStronglyFinal ?_).mp (hy a k)
    rw [← hv]
    exact app_vertex σ a v _
  let g : Δ[1] ⊗ (S : SSet.{u}) ⟶ X :=
    lift (lift (snd _ _ ≫ S.ι ≫ fst _ _) (fst _ _) ≫ c) (snd _ _ ≫ r ≫ snd _ _) ≫ s
  obtain ⟨l, hl, -⟩ := exists_extension_zero_of_invertible S hS g z (by
    rw [hz]
    ext m b
    exact congrArg (fun k => s.app m (k, b.1.2.1, ⟨b.1.2.2, b.2.2.2⟩))
      (congrArg (fun f => f.app m b.1.1) h₀)) fun m b _ hb => by
    let a := A.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.2.1
    let k := K.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.1
    let v : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := ⟨(Δ[n + 1] : SSet.{u}).map
      (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.2.2, hbd _⟩
    have hv : σ.app _ v = x := (congrArg (σ.app _) (hvert b hb _ _ (Or.inl ⟨rfl, rfl⟩))).trans hσx
    refine (congrArg X.IsInvertibleEdge ?_).mp (hx a k)
    rw [← hv]
    refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((comp_homOfVertex σ a v _).trans ?_))
    ext i t
    rfl
  let w : B ⟶ X := lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ l
  refine ⟨curry (curry w), uncurry_injective (uncurry_injective ?_)⟩
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry]
  ext m ⟨k, a, d⟩
  refine Eq.trans (congrArg (fun f => f.app m (stdSimplex.const _ 1 _,
    ⟨(k, a, d.1), trivial, trivial, d.2⟩)) hl) ?_
  exact congrArg (fun k' => s.app m (k', a, d)) (congrArg (fun f => f.app m k) h₁)

/-- Let `c` be a transformation from a map `e` to the identity of `K`. Every functor of two
variables has a map to each functor whose values at the image of `e` are final: it factors through
the constant functor at a final object. -/
theorem nonempty_edge_of_contraction {e : K ⟶ K} (c : K ⊗ Δ[1] ⟶ K) (h₀ : ι₀ ≫ c = e)
    (h₁ : ι₁ ≫ c = 𝟙 K) {t : X _⦋0⦌} (ht : IsStronglyFinal t)
    (x : ((ihom A).obj ((ihom K).obj X)) _⦋0⦌) {y : ((ihom A).obj ((ihom K).obj X)) _⦋0⦌}
    (hy : ∀ a k, IsStronglyFinal ((homOfVertex ((homOfVertex y).app _ a)).app _ (e.app _ k))) :
    Nonempty (Edge x y) := by
  let p : ((ihom A).obj ((ihom K).obj X)) _⦋0⦌ :=
    diagramVertex (SSet.const (diagramVertex (SSet.const t)))
  have hp : ∀ a, homOfVertex ((homOfVertex p).app _ a) = SSet.const t := fun a => by
    rw [homOfVertex_diagramVertex_eq, SSet.const_app_vertex, homOfVertex_diagramVertex_eq]
  have hxp : HasUniqueMap x p := .of_contraction (fst K Δ[1]) (ι₀_fst _) (ι₁_fst _)
    (fun a k => LocalizationExistence.isInvertibleEdge_app _ (by
      rw [lift_fst]
      exact (congrArg K.IsInvertibleEdge (InfinityCat.const_app_one (A := Δ[1]) k
        (SSet.yonedaEquiv (𝟙 Δ[1])))).mpr (isInvertibleEdge_σ k)))
    fun a k => by rwa [hp, SSet.const_app_vertex]
  have hpy : HasUniqueMap p y := .of_contraction c h₀ h₁ (fun a k => by
    rw [hp]
    exact (congrArg X.IsInvertibleEdge (InfinityCat.const_app_one t _)).mpr
      (isInvertibleEdge_σ t)) hy
  obtain ⟨f⟩ := hxp.nonempty_edge
  obtain ⟨g⟩ := hpy.nonempty_edge
  obtain ⟨h, -⟩ := TwoCells.exists_homMk_eq (E := (ihom A).obj ((ihom K).obj X)) (x := x) (y := y)
    (Truncated.HomotopyCategory.homMk f.toTruncated ≫
      Truncated.HomotopyCategory.homMk g.toTruncated)
  exact ⟨h⟩

end Functors

end HasUniqueMap

end ComplementaryLemmas
