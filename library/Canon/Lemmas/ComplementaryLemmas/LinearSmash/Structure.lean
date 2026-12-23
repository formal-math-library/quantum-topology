import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Power
import Canon.AlgebraicTopology.Spectrum.LSpectrum.Basic

/-!
# Smash products given on points are smash structures

## Main definitions

* `ComplementaryLemmas.LinearSmash.SmashData.toLSmashStructure`: the closed symmetric, weakly unital smash
  product on the algebras over a monad, from its description on points.
-/

universe u v w

open CategoryTheory CoordinateFree Opposite

noncomputable section

namespace ComplementaryLemmas.LinearSmash

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {e : (PiLp 2 fun _ : Fin 2 => U) ≃ₗᵢ[ℝ] U}

namespace SmashData

section Functors

variable {𝒜 : Type v} [Category.{w} 𝒜] {pts : 𝒜 ⥤ PointSystem U} (S : SmashData e pts)

/-- The smash product as a functor. -/
@[simps]
def smashFunctor : 𝒜 ⥤ 𝒜 ⥤ 𝒜 where
  obj M :=
    { obj := S.tensor M
      map := S.tensorMap (𝟙 M)
      map_id := S.tensorMap_id M
      map_comp := fun f g => by rw [← S.tensorMap_comp, Category.id_comp] }
  map f :=
    { app := fun N => S.tensorMap f (𝟙 N)
      naturality := fun _ _ g => by
        simp only [← S.tensorMap_comp, Category.id_comp, Category.comp_id] }
  map_id M := NatTrans.ext (funext (S.tensorMap_id M))
  map_comp f g := NatTrans.ext (funext fun N =>
    (congrArg (S.tensorMap (f ≫ g)) (Category.id_comp (𝟙 N)).symm).trans
      (S.tensorMap_comp f g (𝟙 N) (𝟙 N)))

variable [pts.Full] [pts.Faithful]

theorem homEquiv_naturality {M M' N P : 𝒜} (f : M' ⟶ M) (g : S.tensor M N ⟶ P) :
    S.homEquiv (S.tensorMap f (𝟙 N) ≫ g) = f ≫ S.homEquiv g := S.function_ext fun x => by
  rw [ap_comp, eval_homEquiv, eval_homEquiv]
  funext y
  rw [ap_comp, ap_tensorMap, ap_id]

/-- The adjunction of the smash product with `N` and the function spectra `F(N, -)`. -/
def smashAdj (N : 𝒜) : S.smashFunctor.flip.obj N ⊣
    Adjunction.rightAdjointOfEquiv (F := S.smashFunctor.flip.obj N) (fun _ _ => S.homEquiv)
      fun _ _ _ => S.homEquiv_naturality :=
  Adjunction.adjunctionOfEquivRight _ _

/-- The function spectra as a functor. -/
def functionFunctor : 𝒜ᵒᵖ ⥤ 𝒜 ⥤ 𝒜 where
  obj N := Adjunction.rightAdjointOfEquiv (F := S.smashFunctor.flip.obj N.unop)
    (fun _ _ => S.homEquiv) fun _ _ _ => S.homEquiv_naturality
  map f := conjugateEquiv (S.smashAdj _) (S.smashAdj _) (S.smashFunctor.flip.map f.unop)
  map_id N := by
    rw [unop_id, CategoryTheory.Functor.map_id]
    exact conjugateEquiv_id _
  map_comp f g := by
    rw [unop_comp, CategoryTheory.Functor.map_comp]
    exact (conjugateEquiv_comp _ _ _ _ _).symm

/-- The powers as functors. -/
@[simps]
def powFunctor (n : ℕ) : 𝒜 ⥤ 𝒜 where
  obj M := S.pow M n
  map f := S.powMap f n
  map_id M := S.powMap_id M n
  map_comp f g := S.powMap_comp f g n

end Functors

variable {𝕃 : Monad (Spectrum.{u, w} (IndexingSet.univ : IndexingSet U))}
  {pts : 𝕃.Algebra ⥤ PointSystem U} [pts.Full] [pts.Faithful]

/-- A smash product given on points is a smash structure. -/
def toLSmashStructure (S : SmashData e pts)
    (h : ∃ V, Nontrivial (S.sphere.A.obj.space V)) : LSmashStructure 𝕃 where
  smash := S.smashFunctor
  assoc M N P := S.assocIso M N P
  assoc_naturality_left f N P :=
    (S.tensorMap_assocHom f (𝟙 N) (𝟙 P)).trans (by rw [S.tensorMap_id]; rfl)
  assoc_naturality_middle M _ _ g P := S.tensorMap_assocHom (𝟙 M) g (𝟙 P)
  assoc_naturality_right M N _ _ h :=
    (congrArg (S.tensorMap · h ≫ _) (S.tensorMap_id M N).symm).trans
      (S.tensorMap_assocHom (𝟙 M) (𝟙 N) h)
  pentagon M N P Q := S.pentagon M N P Q
  braid := S.braidIso
  braid_naturality_left f N := S.tensorMap_braidHom f (𝟙 N)
  braid_naturality_right M _ _ g := S.tensorMap_braidHom (𝟙 M) g
  hexagon M N P := S.hexagon M N P
  sphere := S.sphere
  unitMap := { app := fun M => S.unitHom M, naturality := fun _ _ f => S.unitHom_naturality f }
  unitMap_assoc M N := S.assocHom_unitHom M N
  smash_sphere_nontrivial := by
    obtain ⟨V, x, y, hxy⟩ := h
    have := S.isIso_unitHom_sphere
    have h (x : S.sphere.A.obj.space V) : (S.unitHom S.sphere).f.hom.map V
        ((inv (S.unitHom S.sphere)).f.hom.map V x) = x :=
      congrArg (fun f : S.sphere ⟶ S.sphere => f.f.hom.map V x) (IsIso.inv_hom_id _)
    exact ⟨V, _, _, fun e => hxy ((h x).symm.trans (e.trans (h y)))⟩
  function := S.functionFunctor
  adj := S.smashAdj
  conjugateEquiv_flip_map _ := rfl
  power := S.powFunctor
  powerAct n σ :=
    { app := fun M => S.powAct M n σ, naturality := fun _ _ f => S.powMap_powAct f n σ }
  powerAct_one n := NatTrans.ext (funext fun M => S.powAct_one M n)
  powerAct_mul n σ τ := NatTrans.ext (funext fun M => S.powAct_mul M n σ τ)
  powerZero := .refl _
  powerOne := .refl _
  powerSucc _ _ := .refl _
  powerSucc_naturality n M M' f := by
    change S.tensorMap (S.powMap f (n + 1)) f ≫ 𝟙 _ =
      𝟙 _ ≫ S.tensorMap (S.powMap f (n + 1)) (𝟙 M) ≫ S.tensorMap (𝟙 _) f
    rw [← S.tensorMap_comp, Category.comp_id, Category.comp_id, Category.id_comp, Category.id_comp]
  powerAct_castSucc n σ M :=
    (Category.comp_id _).trans ((S.powAct_extend M n σ).trans (Category.id_comp _).symm)
  powerAct_swap_zero M := by
    have h : S.powAct M 2 (Equiv.swap 0 1) = S.braidHom M M :=
      (S.permutes_powAct M 1 _).unique (S.permutes_swap_zero M)
    have h₁ : S.tensorMap (𝟙 M) (𝟙 M) = 𝟙 _ := S.tensorMap_id M M
    change S.powAct M 2 (Equiv.swap 0 1) ≫ 𝟙 (S.tensor M M) ≫ S.tensorMap (𝟙 M) (𝟙 M) =
      (𝟙 (S.tensor M M) ≫ S.tensorMap (𝟙 M) (𝟙 M)) ≫ S.braidHom M M
    rw [h₁, h, Category.id_comp, Category.id_comp]
    exact Category.comp_id _
  powerAct_swap_succ n M := by
    have h := (S.permutes_powAct M (n + 2) _).unique (S.permutes_swapLast M n)
    have h₁ := S.tensorMap_id (S.tensor (S.pow M (n + 1)) M) M
    change S.powAct M (n + 3) _ ≫ 𝟙 (S.tensor (S.tensor (S.pow M (n + 1)) M) M) ≫
        S.tensorMap (𝟙 _) (𝟙 M) ≫ S.assocHom _ M M =
      (𝟙 (S.tensor (S.tensor (S.pow M (n + 1)) M) M) ≫ S.tensorMap (𝟙 _) (𝟙 M) ≫
        S.assocHom _ M M) ≫ S.tensorMap (𝟙 _) (S.braidHom M M)
    rw [h₁, h, Category.id_comp, Category.id_comp]
    exact S.swapLast_assocHom _ M

end SmashData

end ComplementaryLemmas.LinearSmash
